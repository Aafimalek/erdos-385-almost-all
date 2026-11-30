module

public import Erdos430SurplusWitness

/-!
A finite interval-coverage certificate. The list is untrusted input; Lean checks
primality, order, overlap and both endpoints. No claim is made outside this range.
-/

namespace Erdos430

private abbrev PrimeNat := { n : ℕ // n.Prime }

private def checkedPrime (n : ℕ) (h : n.Prime := by norm_num) : PrimeNat := ⟨n, h⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def chain : Array (PrimeNat × PrimeNat) := #[
  (checkedPrime 95869, checkedPrime 104309),
  (checkedPrime 95527, checkedPrime 104683),
  (checkedPrime 99689, checkedPrime 100313),
  (checkedPrime 98011, checkedPrime 102031),
  (checkedPrime 96331, checkedPrime 103811),
  (checkedPrime 99643, checkedPrime 100361),
  (checkedPrime 99733, checkedPrime 100271),
  (checkedPrime 97463, checkedPrime 102607),
  (checkedPrime 98297, checkedPrime 101737),
  (checkedPrime 97813, checkedPrime 102241),
  (checkedPrime 99793, checkedPrime 100213),
  (checkedPrime 92387, checkedPrime 108247),
  (checkedPrime 97943, checkedPrime 102107),
  (checkedPrime 96479, checkedPrime 103657),
  (checkedPrime 98663, checkedPrime 101363),
  (checkedPrime 98297, checkedPrime 101741),
  (checkedPrime 98563, checkedPrime 101467),
  (checkedPrime 96823, checkedPrime 103291)]

private def pairAt (i : ℕ) : PrimeNat × PrimeNat :=
  chain[i]?.getD (checkedPrime 2, checkedPrime 2)

private def p (i : ℕ) : ℕ := (pairAt i).1.val
private def q (i : ℕ) : ℕ := (pairAt i).2.val

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem pairs_order : ∀ i : Fin 18, p i ≤ q i := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem overlap : ∀ i : Fin 17, p (i + 1) * q (i + 1) + 40000 <
    p i * q i + p i := by decide +kernel

set_option maxRecDepth 8192 in
private theorem left_endpoint : p 0 * q 0 < 10000000000 := by decide
set_option maxRecDepth 8192 in
private theorem right_endpoint : 10001000000 + 40000 < p 17 * q 17 + p 17 := by decide

/-- Every integer in this interval has a surplus strictly greater than 40000. -/
public theorem surplus_on_million_block {n : ℕ}
    (h₁ : 10000000000 ≤ n) (h₂ : n ≤ 10001000000) : n + 40000 < F n := by
  exact add_lt_F_of_semiprime_chain 40000 17 p q
    (fun i _ => (pairAt i).1.property)
    (fun i _ => (pairAt i).2.property)
    (fun i hi => pairs_order ⟨i, by omega⟩)
    (fun i hi => overlap ⟨i, hi⟩)
    n (left_endpoint.trans_le h₁) (lt_of_le_of_lt (Nat.add_le_add_right h₂ _) right_endpoint)

end Erdos430

#print axioms Erdos430.surplus_on_million_block
