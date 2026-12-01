module

public import Erdos430SurplusWitness

/-!
# Three verified semiprimes cover a full square block
All three products use prime pairs centered at 10,000,044. Lean checks the
six primality proofs and the exact interval endpoints and overlaps.
-/

namespace Erdos430

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prime1 : Nat.Prime 9993337 := by norm_num
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prime2 : Nat.Prime 10006751 := by norm_num
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prime3 : Nat.Prime 9993967 := by norm_num
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prime4 : Nat.Prime 10006121 := by norm_num
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prime5 : Nat.Prime 9994709 := by norm_num
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prime6 : Nat.Prime 10005379 := by norm_num

/-- All 20,000,085 integers in the square block immediately below 10,000,043²
have surplus strictly greater than 1,250,005. -/
public theorem surplus_on_square_block {n : ℕ}
    (hlo : 10000042 ^ 2 < n) (hhi : n ≤ 10000043 ^ 2) :
    n + 1250005 < F n := by
  by_cases h₁ : 9993967 * 10006121 < n
  · by_cases h₂ : 9994709 * 10005379 < n
    · exact add_lt_F_of_semiprime_interval prime5 prime6 (by decide) h₂
        (lt_of_le_of_lt (Nat.add_le_add_right hhi _) (by decide))
    · exact add_lt_F_of_semiprime_interval prime3 prime4 (by decide) h₁
        (lt_of_le_of_lt (Nat.add_le_add_right (le_of_not_gt h₂) _) (by decide))
  · exact add_lt_F_of_semiprime_interval prime1 prime2 (by decide)
      (lt_of_le_of_lt (by decide : 9993337 * 10006751 ≤ 10000042 ^ 2) hlo)
      (lt_of_le_of_lt (Nat.add_le_add_right (le_of_not_gt h₁) _) (by decide))

end Erdos430

#print axioms Erdos430.surplus_on_square_block
