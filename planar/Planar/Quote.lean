import Planar.Echo

/-!
# The first split

The guessed distance b includes five positions already put into the
denominator. After the split two forced reads expose an isolated pulse
and an infinite train of equally spaced pulses.
-/

namespace Planar.Sieve.Test
open Mortality Compiler Tape Flow
variable (t : Test) {a b n : Nat}

private theorem arm_first (pa : 0<a) (ra : a%13=2) (rb : b%13=3) :
    t.start .fork 1 (-ink) (P^a-P^(a+b)) (1+(P^a-P^(a+b))) ⤳ t.offer a b := by
  let B := 1+(P^a-P^(a+b))
  let D := 1-P^b
  have u : Fresh B := by simp (disch := omega) [Fresh,B,mod_zero,zero_pow]
  have eq : P^a-P^(a+b)=P^a*D := by unfold D; rw [pow_add]; ring
  have scan := t.quiet (q := .fork) (by decide) (-ink) pa u.unit eq
    (i := 1) (j := 2) (advance_phase (by change (1+_)%13=2; omega))
  have digit : P ∣ -ink*D-ink*(-1)*B := by
    simp (disch := omega) [D,B,mod_zero,zero_pow]
  have see := signal_head Chart.fork 2 u.unit (d := -1) digit (by decide) (by decide)
  refine scan.thenDo (fire (a := .arm) see (by decide) (by decide) (by intro; rfl) ?_
    ((t.start_here _ _ _ _ _).thenDo (t.evaluate pa ra rb))
    (fun h => by have := (offer_big h).1; omega))
  have first := cut_pulse (q := .fork) (i := 2) (s := -ink) (d := -ink) (t := -ink)
    (D := D) (B := B) (U := echo a b) (by unfold D B echo; rw [pow_add]; ring)
  have port := Pipe.port_act (c := -ink) (q := Chart.guess.atBit 0) (s := ink) (h := 1)
    (by decide) (by decide) (echo a b) B
  rw [show B+1*echo a b=1-P^b by unfold B echo; rw [pow_add]; ring] at port
  exact Pipe.follow first port

/-- Gain at the first pulse in the split calendar. -/
def amplitude := Chart.guess.atBit 0-ink-Chart.split.atBit 1

private theorem mirror_first (V : Int) :
    SameLine ((Key.mirror.fire t.board).act (signal .split 1 amplitude T (T-L*V) 0))
      (wire (Chart.fork.atBit 1) (-ink) V (1+V)) := by
  have cut : SameLine ((Pipe.cut Key.mirror.tag).act
      (signal .split 1 amplitude T (T-L*V) 0)) (ray amplitude (L*V) (T-L*V)) := by
    have first := cut_pulse (q := .split) (i := 1) (s := amplitude) (d := amplitude)
      (D := T) (B := T-L*V) (t := amplitude) (U := L*V) (by ring)
    rwa [show Chart.split.atBit 1+amplitude=Key.mirror.tag by unfold amplitude Key.tag; ring] at first
  refine Pipe.follow cut ?_
  change SameLine ((Pipe.port ink (Chart.fork.atBit 1) H 1 (by decide) (by decide)).act _) _
  rw [Pipe.port,ray,wire,Pipe.change_act,wire]
  have gain : H*amplitude*L = -ink^2*T := by decide
  have shear : amplitude*L-ink*L = ink*T := by decide
  refine scaled (s := ink*T) (by decide) ?_ ?_
  · linear_combination V*gain + (P*Chart.fork.atBit 1*V)*shear
  · linear_combination (P*V)*shear

theorem guessed (pa : 0<a) (ra : a%13=2) (rb : b%13=3) :
    t.leave kick T (T+L*P^(a+b)) a ⤳ t.offer a b := by
  let V := P^a-P^(a+b)
  let B := T-L*V
  have low : P ∣ L*V := by simp (disch := omega) [V,mod_zero,zero_pow]
  have u : ¬P ∣ B := by unfold B; rw [dvd_sub_left low]; decide
  have port := Pipe.port_act (c := ink) (q := Chart.split.atBit 0) (s := G) (h := -1)
    (by decide) (by decide) (P^a*L) (T+L*P^(a+b))
  have enter : ray kick (P^a*T) (T+L*P^(a+b))=ray ink (P^a*L) (T+L*P^(a+b)) := by
    unfold ray wire; congr 1; unfold kick ink; ring
  have exit : wire (Chart.split.atBit 0) G (P^a*L) B =
      wire (Chart.split.atBit 0) amplitude (P^a*T) B := by
    unfold wire
    congr 1
    have scalar : G*L=amplitude*T := by decide
    linear_combination P^a*scalar
  rw [show T+L*P^(a+b)+ -1*(P^a*L)=B by unfold B V; ring,exit,← enter] at port
  have scan := t.quiet (q := .split) (i := 0) (j := 1) (by decide) amplitude pa u
    (A := P^a*T) rfl (advance_phase (by change (0+_)%13=1; omega))
  have hit : P ∣ amplitude*T-ink*(-2)*B := by
    rw [show amplitude*T-ink*(-2)*B=(amplitude*T-ink*(-2)*T)+ink*(-2)*(L*V) by unfold B; ring]
    exact dvd_add (by decide) (dvd_mul_of_dvd_right low _)
  have see := signal_head Chart.split 1 u (d := -2) hit (by decide) (by decide)
  refine (t.same [] port).thenDo ((t.start_here _ _ _ _ _).thenDo (scan.thenDo ?_))
  exact fire (a := .mirror) see (by decide) (by decide) (by intro; rfl) (t.mirror_first V)
    ((t.start_here _ _ _ _ _).thenDo (t.arm_first pa ra rb))
    (fun h => by have := (offer_big h).1; omega)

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

theorem firstGuess (pos : 0<n) (grid : 13 ∣ n) :
    t.start .guess 3 kick (P^n*T) (T+L*P^(n+5)) ⤳ t.menu n := by
  let B := T+L*P^(n+5)
  have low : P ∣ L*P^(n+5) := dvd_mul_of_dvd_right (power_hit (by omega)) _
  have u : ¬P ∣ B := by unfold B; rw [dvd_add_left low]; decide
  have scan := t.unfold_scan .guess kick pos u (i := 3) (j := 2) (A := P^n*T) rfl
    (advance_phase (by change (3+_)%13=2; omega))
  refine scan.thenDo ⟨?_,?_⟩
  · rintro k (endAt|⟨j,early,slot,hit⟩)
    · have digit : P ∣ kick*T-ink*17286*B := by
        rw [show kick*T-ink*17286*B=kick*T-ink*17286*T-ink*17286*(L*P^(n+5)) by unfold B; ring]
        exact dvd_sub (by decide) (dvd_mul_of_dvd_right low _)
      have see := signal_head Chart.guess 2 u (d := 17286) digit (by decide) (by decide)
      exact False.elim ((t.blocked _ see (by decide)).1 k endAt)
    · have offset : (3+j)%13=0 := congrArg Fin.val (Chart.slots slot).2
      let a := n-1-j
      let b := j+6
      have len : n+5=a+b := by unfold a b; omega
      have go := t.guessed (a := a) (b := b) (by unfold a; omega) (by unfold a; omega)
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
    · have go := t.guessed (by omega : 0<a) ra rb
      rw [← len] at go
      rw [show n-1-(b-6)=a by omega]
      exact go.2 next

end Planar.Sieve.Test
