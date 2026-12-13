import Planar.Census

/-!
# The split calculation

One tree for each residue of the delay b. At a cut the closed side
comes first. A pulse is tried before any preceding delayed split.
The two closing instructions require exact equality of both signals.
-/

namespace Planar.Sieve.Calendar

private def tree : List Ticket := [
 .pulse ⟨2,[1,0]⟩ 1 [1] [],
 .pulse ⟨2,[1,0]⟩ 1 [1] [[3]],
 .bisect ⟨-1,[-1,1]⟩,
 .pulse ⟨2,[1,0]⟩ 1 [2] [[1],[4]],
 .pulse ⟨1,[0,1]⟩ (-1) [4] [[1],[2]],
 .pulse ⟨1,[1,-1]⟩ 1 [1] [[4],[4,4]],
 .bisect ⟨0,[-1,2]⟩,
 .bisect ⟨-1,[-1,2]⟩,
 .pulse ⟨1,[1,-1]⟩ 1 [3] [[1],[1,7],[7]],
 .bisect ⟨-1,[-2,3]⟩,
 .pulse ⟨1,[1,-1]⟩ 2 [2] [[1],[1,9],[3],[1,7],[9]],
 .pulse ⟨0,[-1,2]⟩ (-2) [3] [[9],[2],[1],[7],[1,9]],
 .fuse ⟨1,[1,-1]⟩ ⟨1,[0,1]⟩ [1] [2],
 .pulse ⟨1,[0,1]⟩ (-1) [7] [[7],[3]],
 .fuse ⟨1,[0,1]⟩ ⟨1,[1,-1]⟩ [3] [2],
 .fuse ⟨2,[1,0]⟩ ⟨2,[0,2]⟩ [2] [3],
 .close .two ⟨2,[0,2]⟩ [1,1] [3,3] [2,2],
 .pulse ⟨1,[0,1]⟩ (-2) [6] [[1],[6],[2]],
 .pulse ⟨6,[1,0,0]⟩ 1 [1] [[5]],
 .bisect ⟨-5,[-1,0,1]⟩,
 .pulse ⟨6,[1,0,0]⟩ 1 [2] [[1],[4],[1,5],[7]],
 .pulse ⟨1,[0,0,1]⟩ (-1) [7] [[1,4],[5],[1],[2]],
 .pulse ⟨2,[1,0]⟩ 1 [1] [],
 .pulse ⟨2,[1,0]⟩ 1 [1] [[3]],
 .bisect ⟨1,[-1,1]⟩,
 .pulse ⟨2,[1,0]⟩ 1 [2] [[1],[4]],
 .pulse ⟨3,[0,1]⟩ (-1) [4] [[1],[2]],
 .pulse ⟨6,[1,0,0]⟩ 1 [1] [[5]],
 .bisect ⟨-3,[-1,0,1]⟩,
 .pulse ⟨6,[1,0,0]⟩ 1 [2] [[4],[1],[1,5],[7]],
 .pulse ⟨3,[0,0,1]⟩ (-1) [7] [[1,4],[5],[1],[2]],
 .pulse ⟨3,[1,0,-1]⟩ 1 [1] [[4],[4,7],[4,7,7],[7],[7,7]],
 .bisect ⟨-7,[-1,1,-1]⟩,
 .bisect ⟨-8,[-1,1,-1]⟩,
 .bisect ⟨0,[-1,0,2]⟩,
 .bisect ⟨-1,[-1,0,2]⟩,
 .pulse ⟨3,[1,0,-1]⟩ 1 [5] [[1,3],[1,9],[9],[1,9,12],[9,12],[1],[1,12],[12]],
 .pulse ⟨0,[1,0,0,0]⟩ 1 [1] [[3,5],[3,11],[11],[3,11,14],[11,14],[3],[3,14],[14]],
 .fuse ⟨3,[1,0,-1]⟩ ⟨3,[0,0,1]⟩ [1] [2],
 .pulse ⟨3,[0,0,1]⟩ (-1) [12] [[3],[9],[1,9],[9,12],[3,7],[12],[5]],
 .pulse ⟨0,[1,0,0,0]⟩ (-1) [1] [[5],[11],[3,11],[11,14],[5,9],[14],[7]],
 .pulse ⟨3,[0,0,1]⟩ (-2) [11] [[2],[8],[1,8],[8,11],[2,6],[1],[11],[4]],
 .pulse ⟨0,[1,0,0,0]⟩ (-2) [1] [[4],[10],[3,10],[10,13],[4,8],[3],[13],[6]],
 .fuse ⟨3,[0,0,1]⟩ ⟨-4,[-1,1,0]⟩ [1] [2],
 .bisect ⟨-7,[-2,1,1]⟩,
 .bisect ⟨-8,[-2,1,1]⟩,
 .pulse ⟨3,[1,0,-1]⟩ 1 [5] [[1],[1,12],[9],[1,12,12],[1,7],[1,3,12],[12]],
 .pulse ⟨0,[1,0,0,0]⟩ 1 [1] [[3],[3,14],[11],[3,14,14],[3,9],[3,5,14],[14]],
 .fuse ⟨3,[1,0,-1]⟩ ⟨-4,[-1,1,0]⟩ [1] [2],
 .fuse ⟨6,[0,0,2]⟩ ⟨-1,[-1,1,1]⟩ [3] [4],
 .fuse ⟨6,[1,0,0]⟩ ⟨-1,[-1,1,1]⟩ [1] [2],
 .fuse ⟨-1,[0,1,-1]⟩ ⟨-1,[-1,1,1]⟩ [1,4] [2,3],
 .pulse ⟨-1,[-1,1,1]⟩ (-1) [2,7] [[12],[5]],
 .pulse ⟨3,[1,0,0,0]⟩ (-1) [1] [[14],[7]],
 .fuse ⟨3,[0,0,0,1]⟩ ⟨3,[0,1,0,-1]⟩ [5,6] [4,7],
 .fuse ⟨6,[1,0,0,1]⟩ ⟨6,[1,1,0,-1]⟩ [5,6] [4,7],
 .bisect ⟨-7,[-1,-1,1,0]⟩,
 .bisect ⟨-8,[-1,-1,1,0]⟩,
 .pulse ⟨3,[1,0,0,0]⟩ 1 [3] [[1],[1,12]],
 .fuse ⟨-4,[0,-1,1,0]⟩ ⟨3,[1,0,0,0]⟩ [2] [1],
 .close .three ⟨2,[0,0,1,0]⟩ [15] [6,9,9] [7,8,8],
 .pulse ⟨-4,[0,-1,1,0]⟩ (-1) [13] [[11],[1]],
 .pulse ⟨-4,[-1,1,0]⟩ (-1) [8] [[11],[4],[11,11],[6],[1],[2,11],[1,11]],
 .pulse ⟨0,[1,0,0,0]⟩ (-1) [1] [[13],[6],[13,13],[8],[3],[4,13],[3,13]],
 .bisect ⟨-7,[-2,1,1]⟩,
 .bisect ⟨-8,[-2,1,1]⟩,
 .pulse ⟨3,[1,0,-1]⟩ 1 [4] [[1],[1,11],[8],[1,11,11],[1,6],[1,3],[1,3,11],[11]],
 .pulse ⟨0,[1,0,0,0]⟩ 1 [1] [[3],[3,13],[10],[3,13,13],[3,8],[3,5],[3,5,13],[13]],
 .fuse ⟨3,[1,0,-1]⟩ ⟨-4,[-1,1,0]⟩ [1] [2],
 .pulse ⟨-4,[-1,1,0]⟩ 2 [8] [[11],[4],[11,11],[6],[3],[3,11],[1,11]],
 .pulse ⟨0,[1,0,0,0]⟩ 2 [1] [[13],[6],[13,13],[8],[5],[5,13],[3,13]],
 .pulse ⟨-4,[-1,1,0]⟩ 1 [7] [[10],[3],[10,10],[5],[2],[1],[2,10],[1,10]],
 .pulse ⟨0,[1,0,0,0]⟩ 1 [1] [[12],[5],[12,12],[7],[4],[3],[4,12],[3,12]]]

private def roots := [Node.root 1,Node.root 3]

private def complete (s : List Ticket) : Bool :=
  match Node.replay s roots with
  | some [] => true
  | _ => false

private theorem cleared (s : List Ticket) (proof : complete s=true) :
    Node.replay s roots=some [] := by
  unfold complete at proof
  cases h : Node.replay s roots with
  | none => simp [h] at proof
  | some rest =>
    cases rest with
    | nil => rfl
    | cons t ts => simp [h] at proof

-- Replay the 73 instructions in one kernel reduction.
set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private theorem verified : complete tree=true := by decide +kernel

theorem classify {z a b : Int} {x : Live} (hz : (z : Rat)≠0) (law : Follows z x)
    (pa : 4<a) (ha : a%7=2) (big : 4<b) (hb : b%7=1 ∨ b%7=3)
    (hit : x .split ((z : Rat)^a) (1+(-(z : Rat)^a+(z : Rat)^(a+b)))) :
    Landings z x a b := by
  have beginAt : Node.root (b%7) ∈ roots := by rcases hb with h|h <;> simp [roots,h]
  obtain ⟨t,mem,live⟩ := Node.start pa ha big hit
  obtain rfl := List.mem_singleton.mp mem
  exact Node.discharge hz law ⟨_,beginAt,live⟩ (cleared tree verified)

end Planar.Sieve.Calendar
