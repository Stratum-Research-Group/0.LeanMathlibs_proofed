import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.BaseChangeChart
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.LocalizationQuotientMonomial
universe u
open scoped TensorProduct BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts
namespace InteriorMonomialDenominator
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.MonomialBaseChange
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricBaseChange (monoidAlgebraLift monoidAlgebraLift_single)

section
variable {Λ : Type u} [CommRing Λ] {K K' : Type u} [Field K] [Algebra Λ K] [Field K'] [Algebra K K'] [Algebra Λ K']
  [IsScalarTower Λ K K'] {p : ℕ} {A : Subalgebra Λ K} {r l : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ}
  {α β : Fin r → ℤ} (T : ToricAdicChart p A Q e α β) {Q' : AddSubmonoid (Fin (r + l) → ℤ)}
  (hQ : ∀ q ∈ Q, Fin.append q 0 ∈ Q') (tt : Fin l → K'ˣ)

noncomputable def interiorMonomial : A := chartMonomialHom T (Multiplicative.ofAdd ⟨β, T.βint.1⟩)

def HasInteriorMonomialDenominator (x : MonoidAlgebraTensor T hQ) : Prop := ∃ N : ℕ, ∃ a : A, includeSubalgebra T hQ (interiorMonomial T) ^ N * x = includeSubalgebra T hQ a

theorem hasInteriorMonomialDenominator_zero : HasInteriorMonomialDenominator T hQ 0 := ⟨0, 0, by simp⟩

theorem hasInteriorMonomialDenominator_mul_includeSubalgebra {x : MonoidAlgebraTensor T hQ} (b : A) (hx : HasInteriorMonomialDenominator T hQ x) : HasInteriorMonomialDenominator T hQ (x * includeSubalgebra T hQ b) := by
  obtain ⟨N, a, h⟩ := hx
  exact ⟨N, a * b, by rw [← mul_assoc, h, map_mul]⟩

theorem hasInteriorMonomialDenominator_add {x y : MonoidAlgebraTensor T hQ} (hx : HasInteriorMonomialDenominator T hQ x) (hy : HasInteriorMonomialDenominator T hQ y) : HasInteriorMonomialDenominator T hQ (x + y) := by
  obtain ⟨N, a, h1⟩ := hx
  obtain ⟨M, b, h2⟩ := hy
  refine ⟨N + M, interiorMonomial T ^ M * a + interiorMonomial T ^ N * b, ?_⟩
  have e1 : includeSubalgebra T hQ (interiorMonomial T) ^ (N + M) * (x + y) = includeSubalgebra T hQ (interiorMonomial T) ^ M * (includeSubalgebra T hQ (interiorMonomial T) ^ N * x) +
      includeSubalgebra T hQ (interiorMonomial T) ^ N * (includeSubalgebra T hQ (interiorMonomial T) ^ M * y) := by ring
  rw [e1, h1, h2, map_add, map_mul, map_mul, map_pow, map_pow]

theorem hasInteriorMonomialDenominator_single (hB1 : ∀ a ∈ Q', ∃ b ∈ Q, ∃ n : ℕ, a + n • Fin.append β (0 : Fin l → ℤ) = Fin.append b 0) (q : Q') :
    HasInteriorMonomialDenominator T hQ (includeMonoidAlgebra T hQ (AddMonoidAlgebra.single q 1)) := by
  obtain ⟨b, hb, n, hq⟩ := hB1 q q.2
  refine ⟨n, chartMonomialHom T (Multiplicative.ofAdd ⟨b, hb⟩), ?_⟩
  rw [interiorMonomial, ← includeMonoidAlgebra_single_appendZero, ← includeMonoidAlgebra_single_appendZero, includeMonoidAlgebra_single_pow, includeMonoidAlgebra_single_mul]
  congr 2
  apply Subtype.ext
  simp only [AddSubmonoid.coe_add, AddSubmonoidClass.coe_nsmul, coe_appendZeroSubmonoidHom_apply]
  exact (add_comm _ _).trans hq

theorem hasInteriorMonomialDenominator_includeMonoidAlgebra (hB1 : ∀ a ∈ Q', ∃ b ∈ Q, ∃ n : ℕ, a + n • Fin.append β (0 : Fin l → ℤ) = Fin.append b 0)
    (m : AddMonoidAlgebra ULiftInt.{u} Q') : HasInteriorMonomialDenominator T hQ (includeMonoidAlgebra T hQ m) := by
  induction m using AddMonoidAlgebra.induction_linear with
  | zero => rw [map_zero]; exact hasInteriorMonomialDenominator_zero T hQ
  | add f g hf hg => rw [map_add]; exact hasInteriorMonomialDenominator_add T hQ hf hg
  | single q b =>
    letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{u} (appendZeroSubmonoidHom hQ)
    have e1 : (AddMonoidAlgebra.single q b : AddMonoidAlgebra ULiftInt.{u} Q') = AddMonoidAlgebra.single q 1 *
        algebraMap (AddMonoidAlgebra ULiftInt.{u} Q) (AddMonoidAlgebra ULiftInt.{u} Q') (AddMonoidAlgebra.single 0 b) := by
      show _ = AddMonoidAlgebra.single q 1 * AddMonoidAlgebra.mapDomain (appendZeroSubmonoidHom hQ) (AddMonoidAlgebra.single 0 b)
      rw [AddMonoidAlgebra.mapDomain_single, map_zero, AddMonoidAlgebra.single_mul_single, add_zero, one_mul]
    rw [e1, map_mul, includeMonoidAlgebra_algebraMap]
    exact hasInteriorMonomialDenominator_mul_includeSubalgebra T hQ _ (hasInteriorMonomialDenominator_single T hQ hB1 q)

theorem hasInteriorMonomialDenominator (hB1 : ∀ a ∈ Q', ∃ b ∈ Q, ∃ n : ℕ, a + n • Fin.append β (0 : Fin l → ℤ) = Fin.append b 0)
    (x : MonoidAlgebraTensor T hQ) : HasInteriorMonomialDenominator T hQ x := by
  induction x using monoidAlgebraTensor_induction T hQ with
  | h0 => exact hasInteriorMonomialDenominator_zero T hQ
  | hm m a => exact hasInteriorMonomialDenominator_mul_includeSubalgebra T hQ a (hasInteriorMonomialDenominator_includeMonoidAlgebra T hQ hB1 m)
  | hadd x y hx hy => exact hasInteriorMonomialDenominator_add T hQ hx hy

theorem exists_interiorMonomial_pow_mul_eq_zero_of_toExtensionField (hB1 : ∀ a ∈ Q', ∃ b ∈ Q, ∃ n : ℕ, a + n • Fin.append β (0 : Fin l → ℤ) = Fin.append b 0)
    (x : MonoidAlgebraTensor T hQ) (hx : toExtensionField T hQ tt x = 0) : ∃ N : ℕ, includeSubalgebra T hQ (interiorMonomial T) ^ N * x = 0 := by
  obtain ⟨N, a, h⟩ := hasInteriorMonomialDenominator T hQ hB1 x
  have ha : a = 0 := by
    have h2 := congrArg (toExtensionField T hQ tt) h
    rw [map_mul, hx, mul_zero, toExtensionField_includeSubalgebra] at h2
    exact Subtype.ext ((map_eq_zero_iff _ (algebraMap K K').injective).mp h2.symm)
  rw [ha, map_zero] at h
  exact ⟨N, h⟩

theorem includeSubalgebra_interiorMonomial : includeSubalgebra T hQ (interiorMonomial T) = includeMonoidAlgebra T hQ (AddMonoidAlgebra.single (appendZeroSubmonoidHom hQ ⟨β, T.βint.1⟩) 1) :=
  (includeMonoidAlgebra_single_appendZero T hQ _).symm

end

section
variable {Λ : Type u} [CommRing Λ] {K K' : Type u} [Field K] [Algebra Λ K] [Field K'] [Algebra K K'] [Algebra Λ K']
  [IsScalarTower Λ K K'] {p : ℕ} [Fact p.Prime] {A : Subalgebra Λ K} {r l : ℕ} {Q : AddSubmonoid (Fin r → ℤ)}
  {e : Fin r → Kˣ} {α β : Fin r → ℤ} (T : ToricAdicChart p A Q e α β) {Q' : AddSubmonoid (Fin (r + l) → ℤ)}
  (hQ : ∀ q ∈ Q, Fin.append q 0 ∈ Q') (hQ'T : IsToric Q') (tt : Fin l → K'ˣ)
  (hToricFPairFlat : ToricFPairFlatOverMonoidAlgebra.{u} p) (hCN : AdicCompletionNoetherian.{u}) (hRP : FormallyEtaleOfRelativelyPerfect.{u, u} p) (hCR : AdicCompletionIsRelativelyPerfect.{u} p)
  (hFL : FormallyEtaleOfFormallyEtaleModNilpotent.{u, u, u})

theorem eq_zero_of_character_pow_mul_eq_zero {p' r' c' : ℕ} [Fact p'.Prime] {Q₀ : AddSubmonoid (Fin r' → ℤ)} {X : Type u} [CommRing X]
    (T₀ : ToricAdicChartPair p' Q₀ c' X) (q : Q₀) (N : ℕ) (y : X ⧸ Ideal.span {T₀.boundaryEquation})
    (h : Ideal.Quotient.mk _ (T₀.χ (Multiplicative.ofAdd q)) ^ N * y = 0) : y = 0 := by
  induction N generalizing y with
  | zero => simpa using h
  | succ n ih =>
    apply ih
    apply eq_zero_of_character_mul_eq_zero T₀ q
    rw [← mul_assoc, ← pow_succ']; exact h

theorem eq_zero_of_monoidAlgebraLift_pow_mul_eq_zero {p' r' c' : ℕ} [Fact p'.Prime] {Q₀ : AddSubmonoid (Fin r' → ℤ)} {X : Type u} [CommRing X]
    (T₀ : ToricAdicChartPair p' Q₀ c' X) (q : Q₀) (N : ℕ) (y : X ⧸ Ideal.span {T₀.boundaryEquation})
    (h : Ideal.Quotient.mk _ (monoidAlgebraLift T₀.χ (AddMonoidAlgebra.single q 1)) ^ N * y = 0) : y = 0 := by
  rw [monoidAlgebraLift_single] at h
  exact eq_zero_of_character_pow_mul_eq_zero T₀ q N y h

theorem ker_toAdjoinMonomials_le_ker_tensorToChartQuotient (hB1 : ∀ a ∈ Q', ∃ b ∈ Q, ∃ n : ℕ, a + n • Fin.append β (0 : Fin l → ℤ) = Fin.append b 0) :
    RingHom.ker (toAdjoinMonomials T hQ tt) ≤ RingHom.ker (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.MonomialBaseChange.tensorToChartQuotient T hQ hQ'T hToricFPairFlat hCN hRP hCR hFL) := by
  intro x hx
  rw [RingHom.mem_ker] at hx ⊢
  have hx' : toExtensionField T hQ tt x = 0 := congrArg Subtype.val hx
  obtain ⟨N, hN⟩ := exists_interiorMonomial_pow_mul_eq_zero_of_toExtensionField T hQ tt hB1 x hx'
  have h1 : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.MonomialBaseChange.tensorToChartQuotient T hQ hQ'T hToricFPairFlat hCN hRP hCR hFL
      (includeMonoidAlgebra T hQ (AddMonoidAlgebra.single (appendZeroSubmonoidHom hQ ⟨β, T.βint.1⟩) 1) ^ N * x) = 0 := by
    rw [← includeSubalgebra_interiorMonomial, hN, map_zero]
  rw [map_mul, map_pow, tensorToChartQuotient_includeMonoidAlgebra] at h1
  exact eq_zero_of_monoidAlgebraLift_pow_mul_eq_zero (baseChangeChart T hQ hQ'T hToricFPairFlat hCN hRP hCR hFL) _ N _ h1

end

end InteriorMonomialDenominator
end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts
