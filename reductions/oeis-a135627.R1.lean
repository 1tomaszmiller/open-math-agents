import OMAStatements.S_oeis_a135627

-- Problem: A135627: Perfect numbers minus 1.
-- Prime-power existence and compatibility under coprime multiplication suffice.
-- The proof of Euclid's construction is adapted from Aaron Anderson's
-- Archive/Wiedijk100Theorems/PerfectNumbers.lean (Mathlib, Apache-2.0).

namespace OMA.R_oeis_a135627_R1

open ArithmeticFunction Finset
open scoped sigma

/-- Each positive power of a prime divides one less than a Mersenne prime exponent. -/
def H1 : Prop :=
  ∀ r a : ℕ, r.Prime → 0 < a →
    ∃ k : ℕ, (mersenne (k + 1)).Prime ∧ r ^ a ∣ k

/-- Coprime moduli admitting such exponents admit a common exponent. -/
def H2 : Prop :=
  ∀ d e : ℕ, 1 < d → 1 < e → d.Coprime e →
    (∃ k : ℕ, (mersenne (k + 1)).Prime ∧ d ∣ k) →
    (∃ k : ℕ, (mersenne (k + 1)).Prime ∧ e ∣ k) →
    ∃ k : ℕ, (mersenne (k + 1)).Prime ∧ d * e ∣ k

lemma exponent_for_modulus (h1 : H1) (h2 : H2) (d : ℕ) (hd : d ≠ 0) :
    ∃ k : ℕ, (mersenne (k + 1)).Prime ∧ d ∣ k := by
  refine Nat.recOnPosPrimePosCoprime
    (motive := fun d => d ≠ 0 → ∃ k : ℕ, (mersenne (k + 1)).Prime ∧ d ∣ k)
    ?_ ?_ ?_ ?_ d hd
  · exact fun r a hr ha _ => h1 r a hr ha
  · exact fun h => (h rfl).elim
  · exact fun _ => ⟨1, by decide, one_dvd _⟩
  · intro d e hd he hcop ihd ihe _
    exact h2 d e hd he hcop (ihd (by omega)) (ihe (by omega))

lemma sigma_two_pow (k : ℕ) : σ 1 (2 ^ k) = mersenne (k + 1) := by
  simp_rw [sigma_one_apply, mersenne, ← one_add_one_eq_two, ← geom_sum_mul_add 1 (k + 1)]
  norm_num

lemma perfect_of_mersenne_prime (k : ℕ) (hk : (mersenne (k + 1)).Prime) :
    Nat.Perfect (2 ^ k * mersenne (k + 1)) := by
  rw [Nat.perfect_iff_sum_divisors_eq_two_mul, ← mul_assoc, ← pow_succ', ← sigma_one_apply,
    mul_comm,
    isMultiplicative_sigma.map_mul_of_coprime ((Odd.coprime_two_right (by simp)).pow_right _),
    sigma_two_pow]
  · simp [hk, sigma_one_apply]
  · positivity

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a135627.main := by
  intro h1 h2 q hq ho
  obtain ⟨k, hk, hd⟩ := exponent_for_modulus h1 h2 (q - 1) (by have := hq.one_lt; omega)
  refine ⟨2 ^ k * mersenne (k + 1), perfect_of_mersenne_prime k hk, ?_⟩
  have hpower : (2 : ℕ) ^ k ≡ 1 [MOD q] := by
    obtain ⟨a, ha⟩ := hd
    rw [ha, pow_mul]
    simpa using (Nat.ModEq.pow_card_sub_one_eq_one hq ho.coprime_two_right.symm).pow a
  have hdouble : (2 : ℕ) ^ k * 2 ≡ 2 [MOD q] := by
    simpa using hpower.mul_right 2
  have hmersenne : mersenne (k + 1) ≡ 1 [MOD q] := by
    have hleft : 1 ≤ (2 : ℕ) ^ k * 2 := by positivity
    have hright : 1 ≤ (2 : ℕ) := by decide
    have hsub := hdouble.sub hleft hright (Nat.ModEq.refl 1)
    simpa [mersenne, pow_succ] using hsub
  have hproduct : 2 ^ k * mersenne (k + 1) ≡ 1 [MOD q] := by
    simpa using hpower.mul hmersenne
  exact hproduct.symm.dvd'

end OMA.R_oeis_a135627_R1
