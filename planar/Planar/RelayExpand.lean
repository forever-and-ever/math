import Planar.RelayRails

/-! # Every pulse path is a matrix product in the finite graph -/

namespace Planar.Relay
open Sieve Calendar Shuttle Shuttle.Scale Mortality

variable {g : Scale} {c : Clock} {s t : Seat} {k target n : Nat} {d : Int}
  {p : Column} {w : List Stroke} {i l : Rail g} {a : Stroke} {x y : Rat}

theorem Walk.join {σ α : Type} {edge : σ → α → σ → Prop} {m r t : σ} {u v : List α}
    (first : Walk edge m u r) (last : Walk edge r v t) : Walk edge m (u ++ v) t := by
  induction first with
  | nil => exact last
  | step edge _ ih => exact .step edge (ih last)

theorem Walk.count (g : Scale) (s : Seat) (k : Nat) :
    Walk (Hop g) (s, some (g.dial 0)) (List.replicate k .tick) (s, some (g.dial k)) := by
  induction k with
  | zero => exact .nil _
  | succ k ih =>
    rw [List.replicate_succ']
    exact ih.join (.step (.tick s k) (.nil _))

theorem render_ticks (c : Clock) (k : Nat) (p : Column) :
    render (Stroke.act c) (List.replicate k .tick) p = (c.Z^k*p.1, p.2) := by
  induction k with
  | zero => rw [pow_zero, one_mul]; rfl
  | succ k ih =>
    rw [List.replicate_succ, render_cons, ih, pow_succ', mul_assoc]
    rfl

private def Carried (g : Scale) (c : Clock) (target : Nat) (s : Seat) (p : Column) :=
  ∃ w, Walk (Hop g) (s, none) w (bottom g) ∧ render (Stroke.act c) w (terminal c target) = p

private theorem Carried.extend (last : Carried g c target t p)
    (rule : Hop g (s, some (g.dial k)) a (t, none))
    (eq : face s.val x y = (c.Z^k*(a.act c p).1, (a.act c p).2)) :
    Carried g c target s (x,y) := by
  obtain ⟨w, path, endAt⟩ := last
  refine ⟨_, .step (.enter s) ((Walk.count g s k).join (.step rule path)), ?_⟩
  rw [render_cons, render_add, render_ticks, render_cons, endAt, turn_face, ← eq, face_twice]

theorem Track.expand {s : Cursor} (path : Track g c target s n x y) (ok : Within s) :
    ∃ w, Walk (Hop g) (⟨s, ok⟩, none) w (bottom g) ∧
      render (Stroke.act c) w (terminal c target) = (x,y) := by
  change Carried g c target ⟨s, ok⟩ (x,y)
  induction path with
  | stop => exact ⟨[], .nil _, rfl⟩
  | @pulse s k d t l u v x y hit line _ ih =>
    refine (ih hit.seated).extend (k := k) (.read _ _ hit) ?_
    rw [stroke_eq c hit.1]
    exact line
  | @wait s k l u v x y pause line _ ih =>
    exact (ih trivial).extend (k := k) (.wait _ pause) line
  | @rise k l u v valid _ ih =>
    exact (ih trivial).extend (k := k) (.rise valid) rfl

/-- A path of this fixed finite graph sends the terminal column into the
launch line exactly when the corresponding input halts. -/
theorem controlled (g : Scale) (c : Clock) (m : Nat) :
    (∃ w, Walk (Hop g) (top g) w (bottom g) ∧
      let p := render (Stroke.act c) w (terminal c (g.addr (g.input m)))
      p.1 = -c.Z^(seed g)*p.2) ↔ SourceMachine.U2Halts m := by
  constructor
  · rintro ⟨w, path, eq⟩
    let p := render (Stroke.act c) w (terminal c (g.addr (g.input m)))
    obtain ⟨n, run⟩ := path.track c (g.addr (g.input m))
    have ok := (run.low (g.addr_pos (g.input m))).2
    have line : -c.Z^(seed g) = p.1/p.2 := (eq_div_iff (low_ne ok)).mpr eq.symm
    exact (score g c m).mp ⟨n, n, le_rfl, p.1, p.2, run, line⟩
  · intro halt
    obtain ⟨_, run⟩ := sing g c m halt
    obtain ⟨w, path, eq⟩ := run.expand trivial
    refine ⟨w, path, ?_⟩
    rw [eq]
    exact (mul_one _).symm

end Planar.Relay
