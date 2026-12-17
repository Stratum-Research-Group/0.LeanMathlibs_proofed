import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.IntegralMonomialMembership
universe u
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts
namespace MonomialBaseChange
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts

theorem isInterior_mono {r : ℕ} {Q Q' : AddSubmonoid (Fin r → ℤ)} (hIsToric : IsToric Q) (hle : Q ≤ Q') {β : Fin r → ℤ}
    (hβ : IsInterior Q β) : IsInterior Q' β := by
  refine ⟨hle hβ.1, fun a _ => ?_⟩
  have hsub : ∀ v ∈ AddSubgroup.closure (Q : Set (Fin r → ℤ)), ∃ x ∈ Q, ∃ y ∈ Q, v = x - y := by
    intro v hv
    induction hv using AddSubgroup.closure_induction with
    | mem v hv => exact ⟨v, hv, 0, Q.zero_mem, by simp⟩
    | zero => exact ⟨0, Q.zero_mem, 0, Q.zero_mem, by simp⟩
    | add v w _ _ hv hw =>
      obtain ⟨x1, hx1, y1, hy1, rfl⟩ := hv
      obtain ⟨x2, hx2, y2, hy2, rfl⟩ := hw
      exact ⟨x1 + x2, Q.add_mem hx1 hx2, y1 + y2, Q.add_mem hy1 hy2, by abel⟩
    | neg v _ hv =>
      obtain ⟨x, hx, y, hy, rfl⟩ := hv
      exact ⟨y, hy, x, hx, by abel⟩
  obtain ⟨x, hx, y, hy, rfl⟩ := hsub a (by rw [hIsToric.2.2]; exact AddSubgroup.mem_top _)
  obtain ⟨n, hn⟩ := hβ.2 x hx
  refine ⟨n, hle ?_⟩
  have h := Q.add_mem hn hy
  convert h using 1
  abel

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]

def adjoinMonomials (A : Subalgebra Λ K) {r : ℕ} (Q' : AddSubmonoid (Fin r → ℤ)) (e : Fin r → Kˣ) : Subalgebra Λ K :=
  Algebra.adjoin Λ ((A : Set K) ∪ {f | ∃ q ∈ Q', f = unitMonomial e q})

theorem mapToExtensionField_self (A : Subalgebra Λ K) : mapToExtensionField (K' := K) A = A := by
  ext x
  simp only [mapToExtensionField, Subalgebra.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩; simpa using hy
  · intro hx; exact ⟨x, hx, by simp⟩

theorem adjoinMonomials_self_field_eq (A : Subalgebra Λ K) {r : ℕ} (Q' : AddSubmonoid (Fin r → ℤ)) (e : Fin r → Kˣ) :
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.adjoinMonomials (K' := K) A Q' e = adjoinMonomials A Q' e := by
  unfold Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.adjoinMonomials adjoinMonomials; rw [mapToExtensionField_self]

theorem normalization_eq_self (B : Subalgebra Λ K) (hN : ∀ x : K, IsIntegral B x → x ∈ B) : normalization B = B := by
  apply le_antisymm
  · exact Algebra.adjoin_le (fun x hx => hN x hx)
  · intro x hx
    apply Algebra.subset_adjoin
    show IsIntegral B x
    have : IsIntegral B (algebraMap B K ⟨x, hx⟩) := isIntegral_algebraMap
    simpa using this

theorem le_adjoinMonomials (A : Subalgebra Λ K) {r : ℕ} (Q' : AddSubmonoid (Fin r → ℤ)) (e : Fin r → Kˣ) : A ≤ adjoinMonomials A Q' e :=
  fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem unitMonomial_mem_adjoinMonomials (A : Subalgebra Λ K) {r : ℕ} {Q' : AddSubmonoid (Fin r → ℤ)} (e : Fin r → Kˣ) {q : Fin r → ℤ}
    (hq : q ∈ Q') : unitMonomial e q ∈ adjoinMonomials A Q' e :=
  Algebra.subset_adjoin (Or.inr ⟨q, hq, rfl⟩)

theorem exists_add_nsmul_eq_add_nsmul_add_nsmul {r : ℕ} (α q₀ b : Fin r → ℤ) (s t : ℤ) :
    ∃ N k1 k2 : ℕ, b + s • α + t • q₀ + N • (α + q₀) = b + k1 • α + k2 • q₀ := by
  set N : ℕ := (-s).toNat + (-t).toNat with hN
  have h1 : (0 : ℤ) ≤ s + N := by rw [hN]; omega
  have h2 : (0 : ℤ) ≤ t + N := by rw [hN]; omega
  refine ⟨N, (s + N).toNat, (t + N).toNat, ?_⟩
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
  rw [Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2]
  ring

variable {A : Subalgebra Λ K} {r : ℕ} {Q Q' : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ} {α q₀ : Fin r → ℤ}
  (hαQ : α ∈ Q) (hq₀ : q₀ ∈ Q) (hQA : ∀ q ∈ Q, unitMonomial e q ∈ A) (hQQ' : Q ≤ Q')
  (hD1 : ∀ a ∈ Q', ∃ b ∈ Q, ∃ s t : ℤ, a = b + s • α + t • q₀) (hD2 : ∃ a ∈ Q', ∃ s : ℤ, -q₀ = a + s • α)

include hαQ hq₀ hQA hD1 in
theorem unitMonomial_mem_adjoinInv : ∀ a ∈ Q', unitMonomial e a ∈ adjoinInv A (unitMonomial e (α + q₀)) := by
  intro a ha
  obtain ⟨b, hb, s, t, rfl⟩ := hD1 a ha
  obtain ⟨N, k1, k2, hv⟩ := exists_add_nsmul_eq_add_nsmul_add_nsmul α q₀ b s t
  have hw : unitMonomial e (b + k1 • α + k2 • q₀) ∈ A :=
    hQA _ (Q.add_mem (Q.add_mem hb (Q.nsmul_mem hαQ k1)) (Q.nsmul_mem hq₀ k2))
  have hE0 : unitMonomial e (α + q₀) ^ N ≠ 0 := pow_ne_zero _ (unitMonomial_ne_zero _ _)
  have e1 : unitMonomial e (b + s • α + t • q₀) = unitMonomial e (b + k1 • α + k2 • q₀) * (unitMonomial e (α + q₀))⁻¹ ^ N := by
    rw [← hv, unitMonomial_add e (b + s • α + t • q₀) (N • (α + q₀)), unitMonomial_nsmul, inv_pow, mul_assoc, mul_inv_cancel₀ hE0,
      mul_one]
  rw [e1]
  exact (adjoinInv A _).mul_mem (Algebra.subset_adjoin (Or.inl hw))
    ((adjoinInv A _).pow_mem (Algebra.subset_adjoin (Or.inr rfl)) N)

include hαQ hq₀ hQA hD1 in
theorem adjoinMonomials_le_adjoinInv : adjoinMonomials A Q' e ≤ adjoinInv A (unitMonomial e (α + q₀)) := by
  apply Algebra.adjoin_le
  rintro x (hx | ⟨q, hq, rfl⟩)
  · exact Algebra.subset_adjoin (Or.inl hx)
  · exact unitMonomial_mem_adjoinInv hαQ hq₀ hQA hD1 q hq

include hαQ hq₀ hQA hD1 in
theorem exists_pow_mul_mem_of_mem_adjoinMonomials : ∀ c ∈ adjoinMonomials A Q' e, ∃ N : ℕ, unitMonomial e (α + q₀) ^ N * c ∈ A := fun c hc =>
  exists_pow_mul_mem_of_mem_adjoinInv A (hQA _ (Q.add_mem hαQ hq₀)) (unitMonomial_ne_zero _ _) c (adjoinMonomials_le_adjoinInv hαQ hq₀ hQA hD1 hc)

include hD2 in
theorem exists_mem_unitMonomial_mul_pow_eq_pow : ∃ a₁ ∈ Q', ∃ j k : ℕ, unitMonomial e q₀ * unitMonomial e a₁ * unitMonomial e α ^ j = unitMonomial e α ^ k := by
  obtain ⟨a₁, ha₁, s₁, hs⟩ := hD2
  refine ⟨a₁, ha₁, s₁.toNat, (-s₁).toNat, ?_⟩
  rw [← unitMonomial_nsmul, ← unitMonomial_nsmul, ← unitMonomial_add, ← unitMonomial_add]
  congr 1
  have ha : a₁ = -q₀ - s₁ • α := by rw [hs]; abel
  rw [ha]
  funext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, Pi.mul_apply,
    Pi.natCast_apply]
  have h1 : ((s₁.toNat : ℕ) : ℤ) = ((-s₁).toNat : ℕ) + s₁ := by omega
  rw [h1]; ring

include hαQ hQQ' hD2 in
theorem exists_unitMonomial_nsmul_mul_mem_of_pow_mul_mem (c : K) (hc : ∃ N : ℕ, unitMonomial e (α + q₀) ^ N * c ∈ adjoinMonomials A Q' e) :
    ∃ M : ℕ, unitMonomial e (M • α) * c ∈ adjoinMonomials A Q' e := by
  obtain ⟨N, hN⟩ := hc
  obtain ⟨a₁, ha₁, j, k, hjk⟩ := exists_mem_unitMonomial_mul_pow_eq_pow (e := e) hD2
  refine ⟨N + k * N, ?_⟩
  have hmem : (unitMonomial e a₁ * unitMonomial e α ^ j) ^ N * (unitMonomial e (α + q₀) ^ N * c) ∈ adjoinMonomials A Q' e :=
    (adjoinMonomials A Q' e).mul_mem ((adjoinMonomials A Q' e).pow_mem ((adjoinMonomials A Q' e).mul_mem (unitMonomial_mem_adjoinMonomials A e ha₁)
      ((adjoinMonomials A Q' e).pow_mem (unitMonomial_mem_adjoinMonomials A e (hQQ' hαQ)) j)) N) hN
  have e1 : (unitMonomial e a₁ * unitMonomial e α ^ j) ^ N * (unitMonomial e (α + q₀) ^ N * c) = unitMonomial e ((N + k * N) • α) * c := by
    rw [unitMonomial_nsmul, unitMonomial_add]
    calc (unitMonomial e a₁ * unitMonomial e α ^ j) ^ N * ((unitMonomial e α * unitMonomial e q₀) ^ N * c)
        = unitMonomial e α ^ N * (unitMonomial e q₀ * unitMonomial e a₁ * unitMonomial e α ^ j) ^ N * c := by ring
      _ = unitMonomial e α ^ (N + k * N) * c := by rw [hjk]; ring
  rwa [e1] at hmem

include hαQ hq₀ hQA hQQ' hD1 hD2 in
theorem exists_unitMonomial_mul_mem_adjoinMonomials_of_isIntegral (hAn : ∀ x : K, IsIntegral A x → x ∈ A) :
    ∀ x : K, IsIntegral (adjoinMonomials A Q' e) x → ∃ M : ℕ, unitMonomial e (M • α) * x ∈ adjoinMonomials A Q' e := by
  intro x hx
  have hE := hQA _ (Q.add_mem hαQ hq₀)
  have h1 := mem_adjoinInv_of_isIntegral A hAn hE (unitMonomial_ne_zero _ _) x (isIntegral_of_le (adjoinMonomials_le_adjoinInv hαQ hq₀ hQA hD1) hx)
  obtain ⟨N, hN⟩ := exists_pow_mul_mem_of_mem_adjoinInv A hE (unitMonomial_ne_zero _ _) x h1
  exact exists_unitMonomial_nsmul_mul_mem_of_pow_mul_mem hαQ hQQ' hD2 x ⟨N, le_adjoinMonomials A Q' e hN⟩

end
end MonomialBaseChange
end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts
