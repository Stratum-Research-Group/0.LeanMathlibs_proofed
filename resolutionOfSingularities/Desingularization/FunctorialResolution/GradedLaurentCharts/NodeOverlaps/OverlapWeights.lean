import Desingularization.FunctorialResolution.GradedLaurentCharts.ChainStep.FullConstantField
import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroParts
import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroTransfer.NormalizedBlowupTransfer
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.LocalizationAndBaseChange
import Desingularization.FunctorialResolution.GradedLaurentCharts.MaskedBlowupQuotient.Masks
import Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.IdealDescent
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.ChildNormalizedBlowup
import Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.TauTwist
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.MonomialPowers
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.ContractionSpans
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.RootFactorization
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.OverlapWeights
universe u

section

open AddMonoidAlgebra

section

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}

noncomputable def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.maskedWeights (Dset : Finset (Fin r)) (τ : Fin r → K) : Fin r → K := fun D => if D ∈ Dset then τ D else 1

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.maskedWeights_ne_zero {Dset : Finset (Fin r)} {τ : Fin r → K} (h : ∀ D ∈ Dset, τ D ≠ 0) : ∀ D, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.maskedWeights Dset τ D ≠ 0 := by
  intro D
  by_cases hD : D ∈ Dset
  · simp only [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.maskedWeights, if_pos hD]; exact h D hD
  · simp only [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.maskedWeights, if_neg hD]; exact one_ne_zero

noncomputable def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.normQuotient (τ : Fin r → K) (b : K) (w : Fin r → ℤ) : K := b ^ 2 * ∏ D, τ D ^ (-(w D))

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.normQuotient_mul {τ : Fin r → K} (hτ : ∀ D, τ D ≠ 0) (b b' : K) (w w' : Fin r → ℤ) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.normQuotient τ (b * b') (w + w') = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.normQuotient τ b w * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.normQuotient τ b' w' := by
  unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.normQuotient
  have e : (∏ D, τ D ^ (-((w + w') D))) = (∏ D, τ D ^ (-(w D))) * ∏ D, τ D ^ (-(w' D)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun D _ => ?_
    rw [Pi.add_apply, neg_add, zpow_add₀ (hτ D)]
  rw [e]; ring

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.normQuotient_pow {τ : Fin r → K} (hτ : ∀ D, τ D ≠ 0) (b : K) (w : Fin r → ℤ) (n : ℕ) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.normQuotient τ (b ^ n) (n • w) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.normQuotient τ b w ^ n := by
  induction n with
  | zero => simp [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.normQuotient]
  | succ n ih => rw [pow_succ, succ_nsmul, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.normQuotient_mul hτ, ih, pow_succ]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.normQuotient_ne_zero {τ : Fin r → K} (hτ : ∀ D, τ D ≠ 0) {b : K} (hb : b ≠ 0) (w : Fin r → ℤ) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.normQuotient τ b w ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ hb) (Finset.prod_ne_zero_iff.2 fun D _ => zpow_ne_zero _ (hτ D))

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.single_normQuotient (τ : Fin r → K) (b : K) (w : Fin r → ℤ) :
    (single 0 (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.normQuotient τ b w) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = single w b ^ 2 * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ w :=
  (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.sq_mul_tauTwist τ w b).symm

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.tauTwist_maskedWeights_mem {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {Dset : Finset (Fin r)} {τ : Fin r → K}
    (hu : ∀ D ∈ Dset, τ D ≠ 0 ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial D (τ D) ∈ R ∧ single (-(2 • Pi.single D (1 : ℤ))) (τ D)⁻¹ ∈ R ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D ∈ R)
    (w : Fin r → ℤ) (hw : ∀ D ∉ Dset, w D = 0) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.maskedWeights Dset τ) w ∈ R := by
  classical
  refine _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MaskedBlowupQuotient.monomialPower_mem_of_masked (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.maskedWeights_ne_zero fun D hD => (hu D hD).1) R (· ∈ Dset) (fun D hD => ?_) w hw
  simp only [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.maskedWeights, if_pos hD]
  exact ⟨(hu D hD).2.1, (hu D hD).2.2.1⟩

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.weight_eq_zero_of_single_mem {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {s : ℕ} {zG : Fin s → Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {cπ : K} {nπ : Fin r → ℤ}
    {τ : Fin r → K} {Dset : Finset (Fin r)} {dG : Fin r → Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (hI : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionInvariant R zG cπ nπ τ Dset dG)
    {b : K} {w : Fin r → ℤ} (hb : b ≠ 0) (h : single w b ∈ R) : ∀ D ∉ Dset, w D = 0 :=
  hI.2.2.2.2.2.2.2.2.2.2.1 _ h w (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChainStep.isHomogeneousOfDegree_single w b) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChainStep.single_ne_zero hb)

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.mem_traceIdeal_congr {S₁ S₂ : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (h : S₁ = S₂) (D : Fin r) {x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (h1 : x ∈ S₁)
    (h2 : x ∈ S₂) (hx : (⟨x, h1⟩ : S₁) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D S₁) : (⟨x, h2⟩ : S₂) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D S₂ := by
  subst h; exact hx

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.monomialPower_zero (Q : K) (a : ℤ) : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower Q (0 : Fin r → ℤ) a : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = single 0 (Q ^ a) := by
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower, smul_zero]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.exists_eq_mul_of_mem_monomialInverted {Y : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {Q : K} (hQ : Q ≠ 0) (hY : (single 0 Q : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ Y)
    {x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (hx : x ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted Y Q 0) (hxW : x ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroSubalgebra k K r) :
    ∃ z ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart Y, ∃ N : ℕ, x = z * single 0 (Q ^ (-(N : ℤ))) := by
  have h := (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.mem_piInverted_iff hQ hY).1 hx
  refine h.elim fun z hz => hz.2.elim fun N hN => ⟨z, ⟨hz.1, ?_⟩, N, by rw [hN, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.monomialPower_zero]⟩
  have e : z = x * single 0 (Q ^ (N : ℤ)) := by
    rw [hN, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.monomialPower_zero, mul_assoc, single_mul_single, add_zero, ← zpow_add₀ hQ, neg_add_cancel, zpow_zero, ← one_def,
      mul_one]
  rw [e]
  exact Subalgebra.mul_mem _ hxW (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.single_zero_mem_constants _)

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.mem_monomialInverted_zeroPart {Y : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {D : Fin r} {Q : K} (hQ : Q ≠ 0) (hY : (single 0 Q : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ Y)
    {x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (hx : x ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted Y Q 0) (hxW : x ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightZeroSubalgebra k K r D) : x ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D Y) Q 0 := by
  have hY0 : (single 0 Q : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D Y :=
    (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mem_zeroPart_iff D Y _).2 ⟨hY, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.constants_le_weightZero D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.single_zero_mem_constants _)⟩
  have h := (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.mem_piInverted_iff hQ hY).1 hx
  refine h.elim fun z hz => hz.2.elim fun N hN => ?_
  refine (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.mem_piInverted_iff hQ hY0).2 ⟨z, (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mem_zeroPart_iff D Y _).2 ⟨hz.1, ?_⟩, N, hN⟩
  have e : z = x * single 0 (Q ^ (N : ℤ)) := by
    rw [hN, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.monomialPower_zero, mul_assoc, single_mul_single, add_zero, ← zpow_add₀ hQ, neg_add_cancel, zpow_zero, ← one_def,
      mul_one]
  rw [e]
  exact Subalgebra.mul_mem _ hxW (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.constants_le_weightZero D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.single_zero_mem_constants _))

end

section

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [IsDomain A] [Algebra k (FractionRing A)] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.mem_span_of_single_zero_mem_span {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)} {C : Subalgebra A (FractionRing A)}
    (hC : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) = (fun x => single 0 x) '' (C : Set (FractionRing A)))
    (G : Set (FractionRing A)) {x : FractionRing A}
    (hx : (single 0 x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart R) ((fun g => single 0 g) '' G)) :
    x ∈ Submodule.span C G := by
  have key : ∀ y ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart R) ((fun g => (single 0 g : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) '' G),
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroTransfer.augmentation (FractionRing A) r y ∈ Submodule.span C G := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      refine hy.elim fun g hg => ?_
      rw [← hg.2, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroTransfer.augmentation_single]; exact Submodule.subset_span hg.1
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | smul s a _ ha =>
      have hs : (s : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) := s.2
      rw [hC] at hs
      refine hs.elim fun c hc => ?_
      rw [Subalgebra.smul_def, smul_eq_mul, map_mul, ← hc.2, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroTransfer.augmentation_single]
      have := Submodule.smul_mem (Submodule.span C G) (⟨c, hc.1⟩ : C) ha
      rwa [Subalgebra.smul_def] at this
  have := key _ hx
  rwa [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroTransfer.augmentation_single] at this

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.single_zero_mem_of_mem_adjoin {Y : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)} {C₁ C₂ : Subalgebra A (FractionRing A)}
    (h₁ : ∀ x ∈ C₁, (single 0 x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ Y) (h₂ : ∀ x ∈ C₂, (single 0 x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ Y)
    {x : FractionRing A} (hx : x ∈ Algebra.adjoin A ((C₁ : Set (FractionRing A)) ∪ C₂)) :
    (single 0 x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ Y := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · exact h₁ x hx
    · exact h₂ x hx
  | algebraMap a => exact h₁ _ (C₁.algebraMap_mem a)
  | add a b _ _ ha hb => rw [single_add]; exact Y.add_mem ha hb
  | mul a b _ _ ha hb =>
    have := Y.mul_mem ha hb
    rwa [single_mul_single, add_zero] at this

end

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.OverlapWeights
