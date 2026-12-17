import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.EvaluationModUniformizer
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.PointCorrespondence end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.PointCorrespondence
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.WeightedHomogeneity
open Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas  

open Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood   Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.WeightedHomogeneity.quotientConstMap {Rb : Type u} [CommRing Rb] (πb : Rb) (N1 : ℕ) : Rb ⧸ Ideal.span {πb} →+* MvPolynomialModUniformizer πb N1 :=
  Ideal.quotientMap _ (MvPolynomial.C : Rb →+* MvPolynomial (Fin N1) Rb) (by
    rw [Ideal.span_le]
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact Ideal.mem_comap.2 (Ideal.subset_span rfl))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.WeightedHomogeneity.quotientConstMap_mk {Rb : Type u} [CommRing Rb] (πb : Rb) (N1 : ℕ) (x : Rb) :
    quotientConstMap πb N1 (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (MvPolynomial.C x) := by
  simp [quotientConstMap, Ideal.quotientMap_mk]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.WeightedHomogeneity.existsUniqueEvalModUniformizer : ExistsUniqueEvalModUniformizer.{u} := by
  intro Rb _ πb E _ N1 nB q bP
  refine ⟨MvPolynomial.eval₂Hom ((quotientConstMap πb N1).comp q) (fun c => Ideal.Quotient.mk _ (bP c)), ⟨?_, ?_⟩, ?_⟩
  · intro e x hx
    simp [hx, quotientConstMap_mk]
  · intro c
    simp
  · intro ε' ⟨h1, h2⟩
    apply MvPolynomial.ringHom_ext
    · intro e
      obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (q e)
      rw [h1 e x hx.symm]
      simp [← hx, quotientConstMap_mk]
    · intro c
      rw [h2 c]
      simp

section
variable {Rb : Type u} [CommRing Rb] {W : Type} [AddCommGroup W] {N1 : ℕ} {pc : W → Set Rb} {wβ : Fin N1 → W}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.WeightedHomogeneity.isHomogeneousOfWeight_iff_coeff_mem (hpc : IsGradingBySubsets pc) {w : W} {P : MvPolynomial (Fin N1) Rb} :
    IsHomogeneousOfWeight pc wβ w P ↔ ∀ d, P.coeff d ∈ pc (w - ∑ b, d b • wβ b) := by
  constructor
  · intro h d
    by_cases hd : d ∈ P.support
    · obtain ⟨l, hl, he⟩ := h d hd
      rwa [← eq_sub_of_add_eq he]
    · rw [MvPolynomial.notMem_support_iff.1 hd]
      exact hpc.2.1 _
  · intro h d _
    exact ⟨_, h d, sub_add_cancel _ _⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.WeightedHomogeneity.isHomogeneousOfWeight_zero (hpc : IsGradingBySubsets pc) (w : W) : IsHomogeneousOfWeight pc wβ w (0 : MvPolynomial (Fin N1) Rb) :=
  (isHomogeneousOfWeight_iff_coeff_mem hpc).2 fun d => by simpa using hpc.2.1 _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.WeightedHomogeneity.isHomogeneousOfWeight_C (hpc : IsGradingBySubsets pc) {w : W} {x : Rb} (hx : x ∈ pc w) : IsHomogeneousOfWeight pc wβ w (MvPolynomial.C x) := by
  refine (isHomogeneousOfWeight_iff_coeff_mem hpc).2 fun d => ?_
  rw [MvPolynomial.coeff_C]
  split_ifs with h
  · subst h; simpa using hx
  · exact hpc.2.1 _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.WeightedHomogeneity.isHomogeneousOfWeight_add (hpc : IsGradingBySubsets pc) {w : W} {P Q : MvPolynomial (Fin N1) Rb} (hP : IsHomogeneousOfWeight pc wβ w P) (hQ : IsHomogeneousOfWeight pc wβ w Q) :
    IsHomogeneousOfWeight pc wβ w (P + Q) := by
  rw [isHomogeneousOfWeight_iff_coeff_mem hpc] at *
  intro d
  rw [MvPolynomial.coeff_add_apply]
  exact hpc.2.2.2 _ _ _ (hP d) (hQ d)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.WeightedHomogeneity.isHomogeneousOfWeight_mul (hpc : IsGradingBySubsets pc) {w w' : W} {P Q : MvPolynomial (Fin N1) Rb} (hP : IsHomogeneousOfWeight pc wβ w P) (hQ : IsHomogeneousOfWeight pc wβ w' Q) :
    IsHomogeneousOfWeight pc wβ (w + w') (P * Q) := by
  rw [isHomogeneousOfWeight_iff_coeff_mem hpc] at *
  intro d
  rw [MvPolynomial.coeff_mul]
  refine Finset.sum_induction _ (· ∈ pc (w + w' - ∑ b, d b • wβ b)) (fun x y hx hy => hpc.2.2.2 _ _ _ hx hy)
    (hpc.2.1 _) ?_
  intro x hx
  have hx := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
  have he : (w - ∑ b, x.1 b • wβ b) + (w' - ∑ b, x.2 b • wβ b) = w + w' - ∑ b, d b • wβ b := by
    rw [← hx]
    simp only [Finsupp.coe_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
    abel
  exact he ▸ hpc.2.2.1 _ _ _ _ (hP x.1) (hQ x.2)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.WeightedHomogeneity.isHomogeneousOfWeight_sum (hpc : IsGradingBySubsets pc) {w : W} {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin N1) Rb)
    (hf : ∀ i ∈ s, IsHomogeneousOfWeight pc wβ w (f i)) : IsHomogeneousOfWeight pc wβ w (∑ i ∈ s, f i) :=
  Finset.sum_induction _ (IsHomogeneousOfWeight pc wβ w) (fun _ _ => isHomogeneousOfWeight_add hpc) (isHomogeneousOfWeight_zero hpc w) hf

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.WeightedHomogeneity.isHomogeneousOfWeight_zero_weight_prod (hpc : IsGradingBySubsets pc) {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin N1) Rb)
    (hf : ∀ i ∈ s, IsHomogeneousOfWeight pc wβ 0 (f i)) : IsHomogeneousOfWeight pc wβ 0 (∏ i ∈ s, f i) :=
  Finset.prod_induction _ (IsHomogeneousOfWeight pc wβ 0) (fun _ _ ha hb => by simpa using isHomogeneousOfWeight_mul hpc ha hb)
    (by simpa using isHomogeneousOfWeight_C (wβ := wβ) hpc hpc.1) hf

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.WeightedHomogeneity.isHomogeneousOfWeight_zero_weight_pow (hpc : IsGradingBySubsets pc) {P : MvPolynomial (Fin N1) Rb} (hP : IsHomogeneousOfWeight pc wβ 0 P) (n : ℕ) : IsHomogeneousOfWeight pc wβ 0 (P ^ n) := by
  induction n with
  | zero => simpa using isHomogeneousOfWeight_C (wβ := wβ) hpc hpc.1
  | succ n ih => simpa [pow_succ] using isHomogeneousOfWeight_mul hpc ih hP

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.WeightedHomogeneity.isEvalModUniformizer_eval₂Hom {Rb : Type u} [CommRing Rb] (πb : Rb) {E : Type u} [CommRing E] {N1 nB : ℕ}
    (q : E →+* Rb ⧸ Ideal.span {πb}) (bP : Fin nB → MvPolynomial (Fin N1) Rb) :
    IsEvalModUniformizer πb q bP (MvPolynomial.eval₂Hom ((quotientConstMap πb N1).comp q) (fun c => Ideal.Quotient.mk _ (bP c))) :=
  ⟨fun e x hx => by simp [hx, quotientConstMap_mk], fun c => by simp⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.WeightedHomogeneity.mulPolyWeightZeroConstCoeffOneMod : MulPolyWeightZeroConstCoeffOneMod.{u} := by
  intro Rb _ πb N1 W _ pc wβ H₁ F k f hpc hH1 hW1 hFactorHomogeneous hf hf1
  refine ⟨by simpa using isHomogeneousOfWeight_mul hpc hW1 hFactorHomogeneous, ?_⟩
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton'.1 hf1
  obtain ⟨⟨G, ⟨_, n, rfl⟩⟩, hG⟩ := IsLocalization.surj (Submonoid.powers H₁) g
  simp only at hG
  have he : algebraMap (MvPolynomial (Fin N1) Rb) (Localization.Away H₁) (H₁ ^ n * F) =
      algebraMap _ _ (H₁ ^ (n + k) + G * MvPolynomial.C πb * H₁ ^ k) := by
    simp only [map_mul, map_pow, map_add, ← hf, ← hG]
    have : f = 1 + g * algebraMap (MvPolynomial (Fin N1) Rb) (Localization.Away H₁) (MvPolynomial.C πb) := by rw [hg]; ring
    rw [this]; ring
  obtain ⟨⟨_, m, rfl⟩, hm⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers H₁) _).1 he
  have := congrArg MvPolynomial.constantCoeff hm
  simp only [map_mul, map_pow, map_add, hH1, one_pow, one_mul, MvPolynomial.constantCoeff_C] at this
  exact ⟨MvPolynomial.constantCoeff G, by rw [map_mul, hH1, one_mul, this]; ring⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.WeightedHomogeneity.existsWeightZeroLiftConstCoeffOne : ExistsWeightZeroLiftConstCoeffOne.{u} := by
  intro Rb _ πb E _ N1 nB W _ pc wβ q bP ε h₁ hε hpc hbP hc1 hx
  classical
  have hεe : ε = MvPolynomial.eval₂Hom ((quotientConstMap πb N1).comp q) (fun c => Ideal.Quotient.mk _ (bP c)) :=
    (existsUniqueEvalModUniformizer Rb πb E N1 nB q bP).unique hε (isEvalModUniformizer_eval₂Hom πb q bP)
  let xs : (Fin nB →₀ ℕ) → Rb := fun d => if d = 0 then 1 else Classical.choose (hx d)
  have hxs : ∀ d, xs d ∈ pc 0 ∧ q (h₁.coeff d) = Ideal.Quotient.mk _ (xs d) := by
    intro d
    by_cases hd : d = 0
    · subst hd
      simp only [xs, if_true]
      refine ⟨hpc.1, ?_⟩
      rw [← MvPolynomial.constantCoeff_eq, hc1, map_one, map_one]
    · simp only [xs, hd, if_false]
      exact Classical.choose_spec (hx d)
  have hcc : ∀ c, MvPolynomial.constantCoeff (bP c) = 0 := fun c => by
    rw [MvPolynomial.constantCoeff_eq]
    exact (hbP c).1.coeff_eq_zero (by simp)
  refine ⟨∑ d ∈ insert 0 h₁.support, MvPolynomial.C (xs d) * ∏ i ∈ d.support, bP i ^ d i, ?_, ?_, ?_⟩
  · rw [hεe, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq, map_sum]
    have hR : ∀ d : Fin nB →₀ ℕ, Ideal.Quotient.mk (Ideal.span {(MvPolynomial.C πb : MvPolynomial (Fin N1) Rb)})
        (MvPolynomial.C (xs d) * ∏ i ∈ d.support, bP i ^ d i) = ((quotientConstMap πb N1).comp q) (h₁.coeff d) *
        ∏ i ∈ d.support, (Ideal.Quotient.mk (Ideal.span {(MvPolynomial.C πb : MvPolynomial (Fin N1) Rb)}) (bP i)) ^ d i := by
      intro d
      rw [map_mul, map_prod, RingHom.comp_apply, (hxs d).2, quotientConstMap_mk]
      simp
    simp_rw [hR]
    exact (Finset.sum_subset (Finset.subset_insert _ _) (fun d _ hd => by
      rw [MvPolynomial.notMem_support_iff.1 hd]; simp)).symm
  · rw [map_sum, Finset.sum_eq_single_of_mem 0 (Finset.mem_insert_self _ _)]
    · simp [xs]
    · intro d _ hd
      obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.2 hd
      rw [map_mul, map_prod, Finset.prod_eq_zero hi (by rw [map_pow, hcc, zero_pow (Finsupp.mem_support_iff.1 hi)]),
        mul_zero]
  · refine isHomogeneousOfWeight_sum hpc _ _ fun d _ => ?_
    simpa using isHomogeneousOfWeight_mul hpc (isHomogeneousOfWeight_C (wβ := wβ) hpc (hxs d).1)
      (isHomogeneousOfWeight_zero_weight_prod hpc _ _ fun i _ => isHomogeneousOfWeight_zero_weight_pow hpc (hbP i).2 (d i))

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.WeightedHomogeneity
