import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.CompletedBaseChangeChart
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChart
universe u w
open scoped TensorProduct BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts
namespace MonomialBaseChange
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricBaseChange (exists_sub_algebraMap_mem_map_of_pow_le mem_of_algebraMap_mem_map_of_pow_le isRegular_toricMonomial span_pair_pow_add_le_span_pair_pow span_singleton_pow_le_span_pair_pow map_span_pair_pow baseChangeIncludeRight baseChangeIncludeRight_apply
  includeLeft_single_map_eq_includeRight_character primeAndMonomialIdeal completedBaseChangePair baseChangeToCompletion baseChangeToCompletion_apply monoidAlgebraLift monoidAlgebraLift_single baseChangeIncludeLeft baseChange_induction baseChangeLift baseChangeLift_baseChangeIncludeLeft baseChangeLift_baseChangeIncludeRight)

section
variable {p r c : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {X : Type w} [CommRing X]

theorem mem_span_prime_of_uniformizerCharacter_mul_mem (T : ToricAdicChartPair p Q c X) (s : X) (h : T.uniformizerCharacter * s ∈ Ideal.span {((p : ℕ) : X)}) :
    s ∈ Ideal.span {((p : ℕ) : X)} := by
  obtain ⟨φ, ⟨hφχ, _⟩, hφ⟩ := T.flat1
  algebraize [φ]
  have hreg := Module.Flat.isSMulRegular_of_isRegular (M := X ⧸ Ideal.span {((p : ℕ) : X)})
    (isRegular_toricMonomial (k := ZMod p) (Q := Q) c T.α)
  rw [← Ideal.Quotient.eq_zero_iff_mem] at h ⊢
  apply hreg
  show toricMonomial (ZMod p) Q c T.α • (Ideal.Quotient.mk _ s : X ⧸ _) = toricMonomial (ZMod p) Q c T.α • 0
  rw [smul_zero, Algebra.smul_def, RingHom.algebraMap_toAlgebra, hφχ T.α, ← map_mul]
  exact h

theorem boundaryEquation_dvd_of_uniformizerCharacter_mul_eq (T : ToricAdicChartPair p Q c X) (s u : X) (h : T.uniformizerCharacter * s = T.boundaryEquation * u) : ∃ w, s = T.boundaryEquation * w := by
  have e1 : ((p : ℕ) : X) * u = T.uniformizerCharacter * (s + T.g * u) := by
    rw [mul_add, h, ToricAdicChartPair.boundaryEquation]; ring
  have e2 : T.uniformizerCharacter * (s + T.g * u) ∈ Ideal.span {((p : ℕ) : X)} := by
    rw [← e1]; exact Ideal.mem_span_singleton'.mpr ⟨u, mul_comm _ _⟩
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.mp (mem_span_prime_of_uniformizerCharacter_mul_mem T _ e2)
  have e3 : ((p : ℕ) : X) * (u - T.uniformizerCharacter * w) = 0 := by
    rw [mul_sub, e1, ← hw]; ring
  have e4 := T.ptf _ e3
  refine ⟨w, ?_⟩
  rw [ToricAdicChartPair.boundaryEquation]
  linear_combination (-1 : X) * hw - T.g * e4

theorem boundaryEquation_dvd_of_uniformizerCharacter_pow_mul (T : ToricAdicChartPair p Q c X) (N : ℕ) : ∀ s u : X, T.uniformizerCharacter ^ N * s = T.boundaryEquation * u → ∃ w, s = T.boundaryEquation * w := by
  induction N with
  | zero => intro s u h; exact ⟨u, by simpa using h⟩
  | succ N ih =>
    intro s u h
    obtain ⟨w, hw⟩ := ih (T.uniformizerCharacter * s) u (by rw [← h]; ring)
    exact boundaryEquation_dvd_of_uniformizerCharacter_mul_eq T s w hw

theorem eq_zero_of_uniformizerCharacter_pow_mul_eq_zero (T : ToricAdicChartPair p Q c X) (N : ℕ) (x : X ⧸ Ideal.span {T.boundaryEquation})
    (h : Ideal.Quotient.mk _ (T.uniformizerCharacter ^ N) * x = 0) : x = 0 := by
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton'] at h
  obtain ⟨u, hu⟩ := h
  obtain ⟨w, hw⟩ := boundaryEquation_dvd_of_uniformizerCharacter_pow_mul T N s u (by rw [← hu, mul_comm])
  rw [Ideal.Quotient.eq_zero_iff_mem, hw]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)

end

section
variable {p r r' c : ℕ} [Fact p.Prime] {Q : AddSubmonoid (Fin r → ℤ)} {Q' : AddSubmonoid (Fin r' → ℤ)} {S : Type w}
  [CommRing S]

noncomputable def completedBaseChange (hp : p.Prime) (hToricFPairFlat : ToricFPairFlatOverMonoidAlgebra.{w} p) (hCN : AdicCompletionNoetherian.{w})
    (hRP : FormallyEtaleOfRelativelyPerfect.{w, w} p) (hCR : AdicCompletionIsRelativelyPerfect.{w} p) (hFL : FormallyEtaleOfFormallyEtaleModNilpotent.{w, w, w})
    (T : ToricAdicChartPair p Q c S) (hQ' : IsToric Q') (f : Q →+ Q') (a : Q') :
    letI := algebraMonoidAlgebra T.toToricFPair; letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{w} f
    ToricAdicChartPair p Q' c (AdicCompletion (primeAndMonomialIdeal p T.toToricFPair f a) (ToricCompletedBaseChange.CompletedBaseChange p Q Q' S)) :=
  letI := algebraMonoidAlgebra T.toToricFPair; letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{w} f
  { completedBaseChangePair hp hToricFPairFlat hCN hRP hCR hFL T.toToricFPair hQ' f a with
    α := a
    g := baseChangeToCompletion T.toToricFPair f a (baseChangeIncludeRight T.toToricFPair f T.g)
    isAdicComplete := by
      have h := AdicCompletion.isAdicComplete_self (primeAndMonomialIdeal p T.toToricFPair f a)
        (Submodule.fg_span (Set.toFinite _))
      rw [primeAndMonomialIdeal, Ideal.map_span, Set.image_pair, map_natCast] at h
      exact h }

end

section
variable {p r r' c : ℕ} [Fact p.Prime] {Q : AddSubmonoid (Fin r → ℤ)} {Q' : AddSubmonoid (Fin r' → ℤ)} {S : Type w}
  [CommRing S]

theorem natCast_eq_boundaryEquation_add_mul (T : ToricAdicChartPair p Q c S) (f : Q →+ Q') :
    letI := algebraMonoidAlgebra T.toToricFPair; letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{w} f
    ((p : ℕ) : ToricCompletedBaseChange.BaseChange Q Q' S) = baseChangeIncludeRight T.toToricFPair f T.boundaryEquation + baseChangeIncludeRight T.toToricFPair f T.uniformizerCharacter * baseChangeIncludeRight T.toToricFPair f T.g := by
  letI := algebraMonoidAlgebra T.toToricFPair; letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{w} f
  rw [← map_mul, ← map_add, ToricAdicChartPair.boundaryEquation, sub_add_cancel, map_natCast]

theorem primeAndMonomialIdeal_eq (T : ToricAdicChartPair p Q c S) (f : Q →+ Q') :
    letI := algebraMonoidAlgebra T.toToricFPair; letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{w} f
    primeAndMonomialIdeal p T.toToricFPair f (f T.α) = Ideal.span {((p : ℕ) : ToricCompletedBaseChange.CompletedBaseChange p Q Q' S),
      algebraMap (ToricCompletedBaseChange.BaseChange Q Q' S) (ToricCompletedBaseChange.CompletedBaseChange p Q Q' S) (baseChangeIncludeRight T.toToricFPair f T.uniformizerCharacter)} := by
  letI := algebraMonoidAlgebra T.toToricFPair; letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{w} f
  rw [primeAndMonomialIdeal, ToricCompletedBaseChange.baseChangeChart_apply, includeLeft_single_map_eq_includeRight_character]; rfl

theorem exists_baseChange_sub_mem_span (T : ToricAdicChartPair p Q c S) (f : Q →+ Q') (m : ℕ) :
    letI := algebraMonoidAlgebra T.toToricFPair; letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{w} f
    ∀ s : AdicCompletion (primeAndMonomialIdeal p T.toToricFPair f (f T.α)) (ToricCompletedBaseChange.CompletedBaseChange p Q Q' S), ∃ x : ToricCompletedBaseChange.BaseChange Q Q' S,
      s - baseChangeToCompletion T.toToricFPair f (f T.α) x ∈ Ideal.span {baseChangeToCompletion T.toToricFPair f (f T.α) (baseChangeIncludeRight T.toToricFPair f T.boundaryEquation),
        (baseChangeToCompletion T.toToricFPair f (f T.α) (baseChangeIncludeRight T.toToricFPair f T.uniformizerCharacter)) ^ m} := by
  letI := algebraMonoidAlgebra T.toToricFPair; letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{w} f
  intro s
  have hR := natCast_eq_boundaryEquation_add_mul T f
  have hS : ((p : ℕ) : ToricCompletedBaseChange.CompletedBaseChange p Q Q' S) =
      algebraMap (ToricCompletedBaseChange.BaseChange Q Q' S) (ToricCompletedBaseChange.CompletedBaseChange p Q Q' S) (baseChangeIncludeRight T.toToricFPair f T.boundaryEquation) +
      algebraMap (ToricCompletedBaseChange.BaseChange Q Q' S) (ToricCompletedBaseChange.CompletedBaseChange p Q Q' S) (baseChangeIncludeRight T.toToricFPair f T.uniformizerCharacter) *
      algebraMap (ToricCompletedBaseChange.BaseChange Q Q' S) (ToricCompletedBaseChange.CompletedBaseChange p Q Q' S) (baseChangeIncludeRight T.toToricFPair f T.g) := by
    rw [← map_mul, ← map_add, ← hR, map_natCast]
  have hle2 := span_pair_pow_add_le_span_pair_pow _ _ _ _ hS m
  rw [← primeAndMonomialIdeal_eq T f] at hle2
  have hle1 := span_singleton_pow_le_span_pair_pow _ _ _ _ hR m
  obtain ⟨b, hb⟩ := exists_sub_algebraMap_mem_map_of_pow_le _ (Submodule.fg_span (Set.toFinite _)) hle2 s
  obtain ⟨x, hx⟩ := exists_sub_algebraMap_mem_map_of_pow_le _ (Submodule.fg_span_singleton _) hle1 b
  refine ⟨x, ?_⟩
  rw [map_span_pair_pow] at hb hx
  have hx2 := Ideal.mem_map_of_mem (algebraMap (ToricCompletedBaseChange.CompletedBaseChange p Q Q' S)
    (AdicCompletion (primeAndMonomialIdeal p T.toToricFPair f (f T.α)) (ToricCompletedBaseChange.CompletedBaseChange p Q Q' S))) hx
  rw [map_span_pair_pow] at hx2
  simp only [baseChangeToCompletion_apply]
  have e : s - algebraMap (ToricCompletedBaseChange.CompletedBaseChange p Q Q' S) (AdicCompletion (primeAndMonomialIdeal p T.toToricFPair f (f T.α)) (ToricCompletedBaseChange.CompletedBaseChange p Q Q' S))
      (algebraMap (ToricCompletedBaseChange.BaseChange Q Q' S) (ToricCompletedBaseChange.CompletedBaseChange p Q Q' S) x) =
      (s - algebraMap _ _ b) + algebraMap (ToricCompletedBaseChange.CompletedBaseChange p Q Q' S)
        (AdicCompletion (primeAndMonomialIdeal p T.toToricFPair f (f T.α)) (ToricCompletedBaseChange.CompletedBaseChange p Q Q' S))
        (b - algebraMap (ToricCompletedBaseChange.BaseChange Q Q' S) (ToricCompletedBaseChange.CompletedBaseChange p Q Q' S) x) := by
    rw [RingHom.map_sub]; ring
  rw [e]
  exact Ideal.add_mem _ hb hx2

theorem injective_quotient_baseChangeToCompletion (T : ToricAdicChartPair p Q c S) (f : Q →+ Q') (m : ℕ) :
    letI := algebraMonoidAlgebra T.toToricFPair; letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{w} f
    ∀ x : ToricCompletedBaseChange.BaseChange Q Q' S, baseChangeToCompletion T.toToricFPair f (f T.α) x ∈
      Ideal.span {baseChangeToCompletion T.toToricFPair f (f T.α) (baseChangeIncludeRight T.toToricFPair f T.boundaryEquation),
        (baseChangeToCompletion T.toToricFPair f (f T.α) (baseChangeIncludeRight T.toToricFPair f T.uniformizerCharacter)) ^ m} →
      x ∈ Ideal.span {baseChangeIncludeRight T.toToricFPair f T.boundaryEquation, (baseChangeIncludeRight T.toToricFPair f T.uniformizerCharacter) ^ m} := by
  letI := algebraMonoidAlgebra T.toToricFPair; letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{w} f
  intro x hx
  have hR := natCast_eq_boundaryEquation_add_mul T f
  have hS : ((p : ℕ) : ToricCompletedBaseChange.CompletedBaseChange p Q Q' S) =
      algebraMap (ToricCompletedBaseChange.BaseChange Q Q' S) (ToricCompletedBaseChange.CompletedBaseChange p Q Q' S) (baseChangeIncludeRight T.toToricFPair f T.boundaryEquation) +
      algebraMap (ToricCompletedBaseChange.BaseChange Q Q' S) (ToricCompletedBaseChange.CompletedBaseChange p Q Q' S) (baseChangeIncludeRight T.toToricFPair f T.uniformizerCharacter) *
      algebraMap (ToricCompletedBaseChange.BaseChange Q Q' S) (ToricCompletedBaseChange.CompletedBaseChange p Q Q' S) (baseChangeIncludeRight T.toToricFPair f T.g) := by
    rw [← map_mul, ← map_add, ← hR, map_natCast]
  have hle2 := span_pair_pow_add_le_span_pair_pow _ _ _ _ hS m
  rw [← primeAndMonomialIdeal_eq T f] at hle2
  have hle1 := span_singleton_pow_le_span_pair_pow _ _ _ _ hR m
  have h2 := mem_of_algebraMap_mem_map_of_pow_le _ (Submodule.fg_span (Set.toFinite _)) hle2
    (algebraMap (ToricCompletedBaseChange.BaseChange Q Q' S) (ToricCompletedBaseChange.CompletedBaseChange p Q Q' S) x) (by rw [map_span_pair_pow]; exact hx)
  rw [← map_span_pair_pow] at h2
  exact mem_of_algebraMap_mem_map_of_pow_le _ (Submodule.fg_span_singleton _) hle1 x h2

end

section
variable {p r r' c : ℕ} [Fact p.Prime] {Q : AddSubmonoid (Fin r → ℤ)} {Q' : AddSubmonoid (Fin r' → ℤ)} {S : Type u}
  [CommRing S]

theorem monoidAlgebraLift_completedBaseChange_character (hp : p.Prime) (hToricFPairFlat : ToricFPairFlatOverMonoidAlgebra.{u} p) (hCN : AdicCompletionNoetherian.{u})
    (hRP : FormallyEtaleOfRelativelyPerfect.{u, u} p) (hCR : AdicCompletionIsRelativelyPerfect.{u} p) (hFL : FormallyEtaleOfFormallyEtaleModNilpotent.{u, u, u})
    (T : ToricAdicChartPair p Q c S) (hQ' : IsToric Q') (f : Q →+ Q') (a : Q') :
    monoidAlgebraLift (completedBaseChange hp hToricFPairFlat hCN hRP hCR hFL T hQ' f a).χ = (baseChangeToCompletion T.toToricFPair f a).comp (baseChangeIncludeLeft T.toToricFPair f) := by
  apply ToricCompletedBaseChange.addMonoidAlgebra_ringHom_ext
  intro q
  rw [monoidAlgebraLift_single]; rfl

theorem completedBaseChange_uniformizerCharacter (hp : p.Prime) (hToricFPairFlat : ToricFPairFlatOverMonoidAlgebra.{u} p) (hCN : AdicCompletionNoetherian.{u})
    (hRP : FormallyEtaleOfRelativelyPerfect.{u, u} p) (hCR : AdicCompletionIsRelativelyPerfect.{u} p) (hFL : FormallyEtaleOfFormallyEtaleModNilpotent.{u, u, u})
    (T : ToricAdicChartPair p Q c S) (hQ' : IsToric Q') (f : Q →+ Q') :
    (completedBaseChange hp hToricFPairFlat hCN hRP hCR hFL T hQ' f (f T.α)).uniformizerCharacter = baseChangeToCompletion T.toToricFPair f (f T.α) (baseChangeIncludeRight T.toToricFPair f T.uniformizerCharacter) := by
  letI := algebraMonoidAlgebra T.toToricFPair; letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{u} f
  show baseChangeToCompletion T.toToricFPair f (f T.α)
    (AddMonoidAlgebra.single (f T.α) (1 : ULiftInt.{u}) ⊗ₜ[AddMonoidAlgebra ULiftInt.{u} Q] (1 : S)) = _
  rw [includeLeft_single_map_eq_includeRight_character]; rfl

theorem completedBaseChange_boundaryEquation (hp : p.Prime) (hToricFPairFlat : ToricFPairFlatOverMonoidAlgebra.{u} p) (hCN : AdicCompletionNoetherian.{u})
    (hRP : FormallyEtaleOfRelativelyPerfect.{u, u} p) (hCR : AdicCompletionIsRelativelyPerfect.{u} p) (hFL : FormallyEtaleOfFormallyEtaleModNilpotent.{u, u, u})
    (T : ToricAdicChartPair p Q c S) (hQ' : IsToric Q') (f : Q →+ Q') :
    (completedBaseChange hp hToricFPairFlat hCN hRP hCR hFL T hQ' f (f T.α)).boundaryEquation = baseChangeToCompletion T.toToricFPair f (f T.α) (baseChangeIncludeRight T.toToricFPair f T.boundaryEquation) := by
  rw [ToricAdicChartPair.boundaryEquation, completedBaseChange_uniformizerCharacter, ToricAdicChartPair.boundaryEquation, map_sub, map_sub, map_mul, map_mul, map_natCast, map_natCast]; rfl

end

end MonomialBaseChange
end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts
