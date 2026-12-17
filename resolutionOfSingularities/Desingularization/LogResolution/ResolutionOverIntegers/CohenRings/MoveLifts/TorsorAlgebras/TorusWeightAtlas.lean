import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.QuotientChartGenerators
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.AtlasInputData
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.TorusActionHomogeneousSubalgebra
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.UnramifiedOverlapConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TiltChartEtaleSeparable
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (torusWeight extendWeight)

namespace TiltChartMixedData

theorem exists_prod_pow_mem_component {k K : Type u} [Field k] [Field K] [Algebra k K] {jj : ℕ} (G : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.TorusGrading k K jj)
    {ι : Type} (f : ι → K) (hf : ∀ i, ∃ l, f i ∈ G.pc l) (n : ι → ℕ) (s : Finset ι) :
    ∃ l, ∏ i ∈ s, f i ^ n i ∈ G.pc l := by
  classical
  have hpow : ∀ (x : K) (l) (m : ℕ), x ∈ G.pc l → ∃ l', x ^ m ∈ G.pc l' := by
    intro x l m hx
    induction m with
    | zero => exact ⟨0, by rw [pow_zero]; exact G.one⟩
    | succ m ih =>
      obtain ⟨l', hl'⟩ := ih
      exact ⟨l' + l, by rw [pow_succ]; exact G.mul _ _ _ _ hl' hx⟩
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by rw [Finset.prod_empty]; exact G.one⟩
  | insert a s ha ih =>
    obtain ⟨l, hl⟩ := ih
    obtain ⟨la, hla⟩ := hf a
    obtain ⟨l', hl'⟩ := hpow _ _ (n a) hla
    exact ⟨l' + l, by rw [Finset.prod_insert ha]; exact G.mul _ _ _ _ hl' hl⟩

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ} {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} {FV : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety Λ KV j}
    {TD : TiltProductData Vp Λ kb red KV t j FV} {ek : IsSurjectiveReductionWithKernel p red t}

theorem prod_tiltCoord_pow_pow_eq_prod_pow_exponent (γ : Fin TD.r → ℕ) {r₀ : ℕ} (hα : ∀ a, TD.α a = r₀ * γ a) :
    (∏ i, TD.tiltCoord i ^ γ i) ^ r₀ = ∏ i, TD.tiltCoord i ^ TD.α i := by
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [hα, pow_mul']

theorem isUnitIn_tiltCoord_of_isUnitIn_prod {R : Subalgebra kb TD.Kb} (hX : ∀ i, TD.tiltCoord i ∈ R) (γ : Fin TD.r → ℕ) (hγ : ∀ i, 1 ≤ γ i)
    (hU : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsUnitIn R (∏ i, TD.tiltCoord i ^ γ i)) (i : Fin TD.r) : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsUnitIn R (TD.tiltCoord i) := by
  obtain ⟨-, hT0, hTinv⟩ := hU
  set c := TD.tiltCoord i ^ (γ i - 1) * ∏ i' ∈ Finset.univ.erase i, TD.tiltCoord i' ^ γ i' with hc
  have hcR : c ∈ R := mul_mem (pow_mem (hX i) _) (prod_mem (fun i' _ => pow_mem (hX i') _))
  have hT : ∏ i, TD.tiltCoord i ^ γ i = TD.tiltCoord i * c := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), hc, ← mul_assoc, ← pow_succ']
    congr 2
    exact (Nat.sub_add_cancel (hγ i)).symm
  rw [hT] at hT0 hTinv
  have hX0 : TD.tiltCoord i ≠ 0 := left_ne_zero_of_mul hT0
  have hc0 : c ≠ 0 := right_ne_zero_of_mul hT0
  refine ⟨hX i, hX0, ?_⟩
  have : (TD.tiltCoord i)⁻¹ = c * (TD.tiltCoord i * c)⁻¹ := by field_simp
  rw [this]
  exact mul_mem hcR hTinv

theorem one_le_exponent (i : Fin TD.r) : 1 ≤ TD.α i := TD.clauses.2.2.2.2.2.1 i

theorem tiltCoord_mem_component_torusWeight (i : Fin TD.r) : TD.tiltCoord i ∈ TD.T.Fb.G.pc (torusWeight j TD.r i) := (TD.clauses.2.2.2.2.2.2.2.2.2.2.1 i).2

theorem torusWeight_natAdd (i i' : Fin TD.r) : torusWeight j TD.r i (Fin.natAdd j i') = if i = i' then 1 else 0 := by
  by_cases h : i = i'
  · subst h; simp [torusWeight]
  · have h' : ¬ (j + (i' : ℕ) = j + (i : ℕ)) := fun e => h (Fin.ext (by omega))
    rw [if_neg h]
    simp only [torusWeight, Fin.val_natAdd]
    rw [if_neg h']

theorem one_le_of_exponent_eq_mul {γ : Fin TD.r → ℕ} {r₀ : ℕ} (hα : ∀ a, TD.α a = r₀ * γ a) (i : Fin TD.r) : 1 ≤ γ i := by
  have h := one_le_exponent (TD := TD) i
  rw [hα] at h
  rcases Nat.eq_zero_or_pos (γ i) with h0 | h0
  · rw [h0, mul_zero] at h; omega
  · exact h0

theorem le_exponent_of_exponent_eq_mul {γ : Fin TD.r → ℕ} {r₀ : ℕ} (hα : ∀ a, TD.α a = r₀ * γ a) (hr : 0 < r₀) (i : Fin TD.r) :
    γ i ≤ TD.α i := by
  rw [hα]; exact Nat.le_mul_of_pos_left _ hr

section

variable {m : ℕ} (F' : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.TorusVarietyWithBoundary kb TD.Kb (j + TD.r)) (CD : Fin m → TiltChart TD ek) {n0 e0 : ℕ}
  (hn : ∀ a, (CD a).zc.n = n0) (he : ∀ a, (CD a).P.e = e0) (γ : Fin TD.r → ℕ) {r₀ : ℕ}
  (hα : ∀ a, TD.α a = r₀ * γ a) (hr : 0 < r₀)
  (hFT : ∀ a, (residueFieldToTorsorAlgebraOfChart p ek (CD a).kap (CD a).P.J (CD a).P.numUnmatched).FiniteType)

noncomputable abbrev atlasChart (a : Fin m) : TranslatedCoordinateChart (k := kb) (K := TD.Kb) TD.r n0 e0 0 TD.tiltCoord (∏ i, TD.tiltCoord i ^ γ i) :=
  chart (tiltChartCoordinatesCompatible Vp Λ kb) (CD a) (hn a) (he a) (prod_tiltCoord_pow_mem_tiltAffineRing (CD a) γ) (span_tiltUniformizer_le_span_prod_tiltCoord_pow (CD a) γ hα hr) (hFT a)

theorem tiltCoord_ne_zero (i : Fin TD.r) : TD.tiltCoord i ≠ 0 := by
  obtain ⟨-, -, -, -, -, h5, -, h6, -, -, -, -, -, -, h13, -, h15, -⟩ := TD.clauses
  intro hX
  have hsub : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec TD.AAb ⊆ TD.T.Fb.X := h15 ▸ le_rfl
  obtain ⟨S, -, -, ⟨f, hfS, hf0⟩, hS⟩ := TD.T.Fb.idl TD.AAb h13 hsub
  have hR0 : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt TD.AAb ⊥ ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec TD.AAb := ⟨⊥, Ideal.isPrime_bot, rfl⟩
  have h2 : f ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback TD.T.Fb.X TD.T.Fb.π (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt TD.AAb ⊥) :=
    Submodule.subset_span ⟨_, hsub hR0, ⟨le_rfl, subset_rfl⟩, by rw [hS _ hR0]; exact Submodule.subset_span hfS⟩
  rw [h6 _ (hsub hR0), Finset.prod_eq_zero (Finset.mem_univ i)
    (by rw [show ((TD.XbA i : TD.AAb) : TD.Kb) = 0 from hX]; exact zero_pow (by have := h5 i; omega))] at h2
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h2
  exact hf0 (by rw [← ha, smul_zero])

noncomputable def atlas [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] (hX : ∀ R ∈ F'.X, ∃ a, R ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec (CD a).D.Rb)
    (hXsub : ∀ a, Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec (CD a).D.Rb ⊆ F'.X) (hpc : ∀ l f, f ∈ TD.T.Fb.G.pc l → f ∈ F'.G.pc l)
    (hπ : ∀ R ∈ F'.X, F'.π R = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spanIn R {∏ i, TD.tiltCoord i ^ TD.α i})
    (hovl : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ExistsUnramifiedOverlapChart Vp Λ kb) (hadd : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ExistsUnramifiedOverlapTaylorMap Vp Λ kb) (hp : FV.p = p)
    (hek : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters FV t) : TranslatedCoordinateAtlas F' where
  tor := Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.TorusPresentationProperties.torusPresentation F'.G
  isTor := Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.TorusPresentationProperties.isTorusPresentation_torusPresentation F'.G
  r := TD.r
  X := TD.tiltCoord
  T := ∏ i, TD.tiltCoord i ^ γ i
  r₀ := r₀
  M := n0
  E := e0
  nB := 0
  ι := Fin m
  fin := inferInstance
  Y := atlasChart CD hn he γ hα hr hFT
  chart a := ⟨(TD.T.chRb (CD a).D (CD a).mem).1, hXsub a⟩
  cover := hX
  sep a := ⟨(castCoord_etale_and_separable (CD a) (hn a) (he a)).2, (castCoord_etale_and_separable (CD a) (hn a) (he a)).2⟩
  etale a := ⟨(castCoord_etale_and_separable (CD a) (hn a) (he a)).1, (castCoord_etale_and_separable (CD a) (hn a) (he a)).1⟩
  T_ne := Finset.prod_ne_zero_iff.2 (fun i _ => pow_ne_zero _ (tiltCoord_ne_zero i))
  T_X := prod_mem (fun i _ => pow_mem (Subfield.subset_closure (Set.mem_range_self i)) _)
  r₀_pos := hr
  π_eq R hR := by
    rw [hπ R hR, ← prod_tiltCoord_pow_pow_eq_prod_pow_exponent γ hα]
    exact ⟨Submodule.subset_span rfl, fun x hx => hx⟩
  hom a := ⟨mixHom_castCoord (CD a) (hn a) (he a) F'.G hpc, mixHom_castCoord (CD a) (hn a) (he a) F'.G hpc⟩
  T_hom := exists_prod_pow_mem_component F'.G TD.tiltCoord (fun i => ⟨_, hpc _ _ (tiltCoord_mem_component_torusWeight i)⟩) γ Finset.univ
  X_wt := ⟨fun i => torusWeight j TD.r i, fun i' => Fin.natAdd j i', fun i => hpc _ _ (tiltCoord_mem_component_torusWeight i), torusWeight_natAdd⟩
  X_unit R hR hU i := by
    obtain ⟨a, ha⟩ := hX R hR
    exact isUnitIn_tiltCoord_of_isUnitIn_prod (fun i => ExistsInputOfAtlas.le_of_mem_spec ha (tiltCoord_mem_tiltAffineRing (CD a) i)) γ (one_le_of_exponent_eq_mul hα) hU i
  t0 _ := fun _ h _ => h
  add _ := fun _ _ _ _ _ h2 h3 _ => h3.trans h2.symm
  translation_fixes_monomialCoords _ := fun _ => rfl
  lc1 a := quotientChart_generated_by_coords (CD a) (hn a) (he a) _ _ (hFT a)
  inv a := ⟨(atlasChart CD hn he γ hα hr hFT a).sb, rfl, fun c => Fin.elim0 c⟩
  ovlA i l hil R hR hT := hovl red t FV TD ek CD n0 hn _ hp hek ⟨γ, le_exponent_of_exponent_eq_mul hα hr, rfl⟩ i l hil R hR hT
  ovlB i l hil R hR hT := hovl red t FV TD ek CD n0 hn _ hp hek ⟨γ, le_exponent_of_exponent_eq_mul hα hr, rfl⟩ i l hil R hR hT
  addX i l hil R hR hT q hq := hadd red t FV TD ek CD n0 e0 hn he _ hp hek ⟨γ, le_exponent_of_exponent_eq_mul hα hr, rfl⟩ i l hil R hR hT q hq

end

end TiltChartMixedData

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
