import Planar.Crossing

/-!
# The first split

The guessed distance b includes five positions put into the
denominator. The split followed by the mirror prepares a signal
whose first reading by the gate launches both pulse trains.
-/

namespace Planar.Sieve.Test
open Mortality Compiler Tape Flow
variable (t : Test) {a b n : Nat}

private theorem mirror_first (V : Int) :
    SameLine ((Key.mirror.fire t.board).act (signal .split 1 amplitude T (T+L*V) 0))
      (wire (Chart.fork.atBit 0) ink V (1+V)) := by
  have cut : SameLine ((Pipe.cut Key.mirror.tag).act
      (signal .split 1 amplitude T (T+L*V) 0)) (ray amplitude (-(L*V)) (T+L*V)) := by
    have first := cut_pulse (q := .split) (i := 1) (s := amplitude) (d := amplitude)
      (D := T) (B := T+L*V) (t := amplitude) (U := -(L*V)) (by ring)
    rwa [show Chart.split.atBit 1+amplitude=Key.mirror.tag by unfold amplitude Key.tag; ring] at first
  refine Pipe.follow cut ?_
  change SameLine ((Pipe.port ink 0 (-H) (-1) (by decide) (by decide)).act _) _
  rw [show Chart.fork.atBit 0=0 by decide,Pipe.port,ray,wire,Pipe.change_act,wire]
  have gain : H*amplitude*L=ink^2*T := by decide
  have shear : amplitude*L+ink*L=ink*T := by decide
  refine scaled (s := ink*T) (by decide) ?_ ?_
  · linear_combination V*gain
  · linear_combination (P*V)*shear

private theorem ordinary_first (V : Int) :
    SameLine ((Pipe.cut ink).act (signal .split 1 amplitude T (T+L*V) 0))
      (wire (Chart.cross.atBit 1) (-amplitude) (L*V) (T+L*V)) := by
  have cross : amplitude+Chart.split.atBit 1=ink+P*Chart.cross.atBit 1 := by decide
  rw [signal,wire,Pipe.cut_act,wire,pow_one]
  refine scaled (s := P) (by decide) ?_ rfl
  linear_combination P*(T+L*V)*cross

theorem guessed (safe : t.Secure) (pa : 0<a) (ra : a%13=2) (rb : b%13=3) :
    t.leave kick T (T+L*P^(a+b)) a ⤳ t.offer a b := by
  let V := P^a*(1+P^b)
  let B := T+L*V
  have low : P ∣ L*V := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (power_hit pa) _) _
  have u : ¬P ∣ B := by unfold B; rw [dvd_add_left low]; decide
  have port := Pipe.port_act (c := ink) (q := Chart.split.atBit 0) (s := G) (h := 1)
    (by decide) (by decide) (P^a*L) (T+L*P^(a+b))
  have enter : ray kick (P^a*T) (T+L*P^(a+b))=ray ink (P^a*L) (T+L*P^(a+b)) := by
    unfold ray wire; congr 1; unfold kick ink; ring
  have exit : wire (Chart.split.atBit 0) G (P^a*L) B =
      wire (Chart.split.atBit 0) amplitude (P^a*T) B := by
    unfold wire
    congr 1
    have scalar : G*L=amplitude*T := by decide
    linear_combination P^a*scalar
  rw [show T+L*P^(a+b)+1*(P^a*L)=B by unfold B V; rw [pow_add]; ring,exit,← enter] at port
  have scan := t.quiet (q := .split) (i := 0) (j := 1) (by decide) amplitude pa u
    (A := P^a*T) rfl (advance_phase (by change (0+_)%13=1; omega))
  have hit : P ∣ amplitude*T-ink*1*B := by
    rw [show amplitude*T-ink*1*B=(amplitude*T-ink*T)-ink*(L*V) by unfold B; ring]
    exact dvd_sub (by decide) (dvd_mul_of_dvd_right low _)
  have see := signal_head Chart.split 1 u (d := 1) hit (by decide) (by decide)
  refine (t.same [] port).thenDo ((t.start_here _ _ _ _ _).thenDo (scan.thenDo ?_))
  have go := (t.start_here .fork 0 ink V (1+V)).thenDo (t.launch safe ra rb)
  refine (choice (a := .mirror) (r := .cross) (j := 1) see (by decide) (by decide) (by intro; rfl)
    crossing (ordinary_first V) (t.mirror_first V) go (k := a-1)
    (fun h => by change 9≤a-1; have := (offer_big h).1; omega)).thenDo ?_
  exact Flow.right (t.cross_dead ra rb) (Flow.refl _)

/-- All possible outcomes of the contraction command. -/
def menu (t : Test) (n : Nat) : Flow :=
  ⟨∃ r : Ratio, ∃ d, n+5=r.den*d ∧ (t.paid r (r.num*d)).succeeds,
   fun k => ∃ r : Ratio, ∃ d, n+5=r.den*d ∧ (t.paid r (r.num*d)).within k⟩

private theorem book {k : Nat} (len : n+5=a+b) (hit : (t.offer a b).within k) :
    (t.menu n).within k := by
  unfold offer at hit
  split at hit
  · obtain ⟨eq,win|win⟩ := hit
    · exact ⟨.two,b-a,by change n+5=5*(b-a); omega,win⟩
    · exact ⟨.three,b-a,by change n+5=5*(b-a); omega,win⟩
  · obtain ⟨eq,win⟩ := hit
    exact ⟨.six,b,by change n+5=6*b; omega,by simpa [Ratio.num] using win⟩

private theorem request (h : (t.menu n).succeeds) :
    ∃ a b, n+5=a+b ∧ (t.offer a b).succeeds := by
  obtain ⟨r,d,len,win⟩ := h
  have high := big win
  cases r with
  | six =>
    simp only [Ratio.den,Ratio.num,one_mul] at len win
    refine ⟨5*d,d,by omega,?_⟩
    rw [offer,if_neg (by omega)]
    exact ⟨rfl,win⟩
  | two =>
    simp only [Ratio.den,Ratio.num] at len high
    refine ⟨2*d,3*d,by omega,?_⟩
    rw [offer,if_pos (by omega),show 3*d-2*d=d by omega]
    exact ⟨rfl,.inl win⟩
  | three =>
    simp only [Ratio.den,Ratio.num] at len high
    refine ⟨2*d,3*d,by omega,?_⟩
    rw [offer,if_pos (by omega),show 3*d-2*d=d by omega]
    exact ⟨rfl,.inr win⟩

theorem firstGuess (safe : t.Secure) (pos : 0<n) (grid : 13 ∣ n) :
    t.start .guess 3 kick (P^n*T) (T+L*P^(n+5)) ⤳ t.menu n := by
  let B := T+L*P^(n+5)
  have low : P ∣ L*P^(n+5) := dvd_mul_of_dvd_right (power_hit (by omega)) _
  have u : ¬P ∣ B := by unfold B; rw [dvd_add_left low]; decide
  have scan := t.unfold_scan .guess kick pos u (i := 3) (j := 2) (A := P^n*T) rfl
    (advance_phase (by change (3+_)%13=2; omega))
  refine scan.thenDo ⟨?_,?_⟩
  · rintro k (endAt|⟨j,early,slot,hit⟩)
    · have digit : P ∣ kick*T-ink*25930*B := by
        rw [show kick*T-ink*25930*B=kick*T-ink*25930*T-ink*25930*(L*P^(n+5)) by unfold B; ring]
        exact dvd_sub (by decide) (dvd_mul_of_dvd_right low _)
      have see := signal_head Chart.guess 2 u (d := 25930) digit (by decide) (by decide)
      exact False.elim ((t.blocked _ see (by decide)).1 k endAt)
    · have offset : (3+j)%13=0 := congrArg Fin.val (Chart.slots slot).2
      let a := n-1-j
      let b := j+6
      have len : n+5=a+b := by unfold a b; omega
      have go := t.guessed safe (a := a) (b := b) (by unfold a; omega) (by unfold a; omega)
        (by unfold b; omega)
      rw [← len] at go
      exact t.book len (go.1 k hit)
  · intro win
    obtain ⟨a,b,len,next⟩ := t.request win
    obtain ⟨size,room,form⟩ := offer_big next
    have rb : b%13=3 := by omega
    have ra : a%13=2 := by omega
    refine .inr ⟨b-6,by omega,by omega,?_,?_⟩
    · rw [advance_phase (i := 3) (k := b-6) (j := 0) (by change (3+_)%13=0; omega)]
      rfl
    · have go := t.guessed safe (by omega : 0<a) ra rb
      rw [← len] at go
      rw [show n-1-(b-6)=a by omega]
      exact go.2 next

end Planar.Sieve.Test
