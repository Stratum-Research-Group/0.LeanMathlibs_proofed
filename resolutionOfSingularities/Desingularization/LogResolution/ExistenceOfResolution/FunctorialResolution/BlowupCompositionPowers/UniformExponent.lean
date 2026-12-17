import Desingularization.HironakaResolution.Schemes.AffineOpens
import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplementOverZ
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupComposition.StabilityConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCompositionPowers.MapPowers
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCompositionPowers.Saturation
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.NormalizationSectionsComparison.NonZeroDivisorIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.NormalizedBlowupComp
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.NormalizedBlowupSections
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.NormalizedBlowupSectionsSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCompositionPowers.UniformExponent
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCompositionPowers.exists_uniform_exponent {A : Type u} [CommRing A] (I : Ideal A) (G : Finset A) (hGI : ∀ b ∈ G, b ∈ I) (d : ℕ)
    (r : A) (h : ∀ b ∈ G, ∃ N, b ^ N * r ∈ I ^ (N + d)) : ∃ N, ∀ b ∈ G, b ^ N * r ∈ I ^ (N + d) := by
  classical
  choose! Nf hNf using h
  refine ⟨G.sup Nf, fun b hb => ?_⟩
  have hle : Nf b ≤ G.sup Nf := Finset.le_sup hb
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
  rw [hk, show b ^ (Nf b + k) * r = b ^ k * (b ^ Nf b * r) by ring,
    show Nf b + k + d = k + (Nf b + d) by omega, pow_add I]
  exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (hGI b hb) k) (hNf b hb)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCompositionPowers.exists_nonZeroDivisor_mem_ideal {X : Scheme.{u}} [IsNoetherian X] [IsReduced X] (I : X.IdealSheafData)
    (hI : IsNowhereDense (I.support : Set X)) (U : X.affineOpens) :
    ∃ c ∈ nonZeroDivisors Γ(X, U.1), c ∈ I.ideal U := by
  have hD : Dense ((I.support.compl : X.Opens) : Set X) := by
    have h0 := hI
    unfold IsNowhereDense at h0
    rw [I.support.isClosed.closure_eq] at h0
    exact interior_eq_empty_iff_dense_compl.1 h0
  obtain ⟨a, ha, hle⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.NormalizationSectionsComparison.exists_nonZeroDivisor_basicOpen_le U _ hD
  have hrad : a ∈ (I.ideal U).radical := by
    rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
    rintro p ⟨hp, hpp⟩
    by_contra hap
    let y : PrimeSpectrum Γ(X, U.1) := ⟨p, hpp⟩
    have hx : U.2.fromSpec y ∈ X.basicOpen a :=
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.fromSpec_apply_mem_basicOpen_iff U y a).2 hap
    have hxs : U.2.fromSpec y ∉ I.support := hle hx
    apply hxs
    rw [Scheme.IdealSheafData.mem_support_iff_of_mem (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.fromSpec_apply_mem U y),
      Scheme.mem_zeroLocus_iff]
    intro f hf hfx
    exact ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.fromSpec_apply_mem_basicOpen_iff U y f).1 hfx) (hp hf)
  obtain ⟨n, hn⟩ := hrad
  exact ⟨a ^ n, pow_mem ha n, hn⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCompositionPowers.mul_kernelOfPowMul_le {X W : Scheme.{u}} (π : W ⟶ X) (I : X.IdealSheafData) (J : W.IdealSheafData) (d : ℕ) :
    I * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.kernelOfPowMul π I J d ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.kernelOfPowMul π I J (d + 1) := by
  show I * ((I.comap π) ^ d * J).map π ≤ ((I.comap π) ^ (d + 1) * J).map π
  rw [Scheme.IdealSheafData.le_map_iff_comap_le, _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul, pow_succ', mul_assoc]
  intro V
  exact Ideal.mul_mono_right (Scheme.IdealSheafData.comap_map_le _ π V)

end

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.kernel_of_pow_mul_stable : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupComposition.KernelOfPowMulStable.{u} := by
  intro X W₁ _ π₁ I J hred hI hπ
  have hloc : ∀ U : X.affineOpens, ∃ d₀ : ℕ, ∀ d ≥ d₀,
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.kernelOfPowMul π₁ I J (d + 1)).ideal U ≤
        (I * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.kernelOfPowMul π₁ I J d).ideal U := by
    intro U
    have : IsNoetherianRing Γ(X, U.1) := IsLocallyNoetherian.component_noetherian U
    obtain ⟨G, hG⟩ := (IsNoetherian.noetherian (I.ideal U) : (I.ideal U).FG)
    obtain ⟨c, hc, hcI⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCompositionPowers.exists_nonZeroDivisor_mem_ideal I hI U
    have hGI : ∀ b ∈ G, b ∈ I.ideal U := fun b hb => hG ▸ Ideal.subset_span hb
    obtain ⟨d₀, hd₀⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCompositionPowers.exists_eq_mul_of_saturation (I.ideal U) G hG hc hcI
      (fun d => (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.kernelOfPowMul π₁ I J d).ideal U)
      (fun d => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCompositionPowers.mul_kernelOfPowMul_le π₁ I J d U)
      (fun d r hr => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCompositionPowers.exists_uniform_exponent _ G hGI d r fun b hb =>
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCompositionPowers.exists_pow_mul_mem_of_mem_map π₁ I hπ U.2 ((I.comap π₁) ^ d * J) d
          (_root_.AlgebraicGeometry.Scheme.IdealSheafData.mul_le_right _ _) ⟨b, hGI b hb⟩ hr)
    exact ⟨d₀, fun d hd => (hd₀ d hd).le⟩
  choose d₀ hd₀ using hloc
  have hcov : ∀ x : X, ∃ U : X.affineOpens, x ∈ (U : X.Opens) := fun x => _root_.AlgebraicGeometry.Scheme.exists_affineOpens_mem x
  choose V hV using hcov
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x => ((V x : X.Opens) : Set X))
    (fun x => (V x).1.2) (fun x _ => Set.mem_iUnion.2 ⟨x, hV x⟩)
  refine ⟨t.sup (fun x => d₀ (V x)), fun d hd => le_antisymm ?_ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCompositionPowers.mul_kernelOfPowMul_le π₁ I J d)⟩
  refine Scheme.IdealSheafData.le_of_iSup_eq_top (fun i : t => V i.1) ?_
    (fun i => hd₀ (V i.1) d ((Finset.le_sup (f := fun x => d₀ (V x)) i.2).trans hd))
  rw [eq_top_iff]
  intro w _
  obtain ⟨i, hi, hwi⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ w))
  exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨i, hi⟩, hwi⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCompositionPowers.UniformExponent
