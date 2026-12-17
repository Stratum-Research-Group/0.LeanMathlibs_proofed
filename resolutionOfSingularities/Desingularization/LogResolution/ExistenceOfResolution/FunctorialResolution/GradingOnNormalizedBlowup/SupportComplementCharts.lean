import Desingularization.HironakaResolution.BlowupUniversalProperty
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.GradedOpens
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.Projections
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.WeightSpaces
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.ChartRestriction
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.SectionNonZeroDivisors
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.BlowupAffineCharts
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.BlowupAffineChartsSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.SupportComplementCharts
open AlgebraicGeometry CategoryTheory

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.supportComplement {X : Scheme.{u}} (I : X.IdealSheafData) : X.Opens :=
  ⟨(I.support : Set X)ᶜ, I.support.isClosed.isOpen_compl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.basicOpen_le_supportComplement {X : Scheme.{u}} {I : X.IdealSheafData} {U : X.affineOpens} {a : Γ(X, U.1)}
    (ha : a ∈ I.ideal U) : X.basicOpen a ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.supportComplement I := by
  intro x hx hxs
  rw [SetLike.mem_coe, Scheme.IdealSheafData.mem_support_iff_of_mem (X.basicOpen_le a hx),
    Scheme.mem_zeroLocus_iff] at hxs
  exact hxs a ha hx

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.exists_of_mem_supportComplement {X : Scheme.{u}} {I : X.IdealSheafData} {U : X.affineOpens} {x : X}
    (hxU : x ∈ U.1) (hx : x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.supportComplement I) : ∃ k ∈ I.ideal U, x ∈ X.basicOpen k := by
  by_contra h
  push Not at h
  apply hx
  rw [SetLike.mem_coe, Scheme.IdealSheafData.mem_support_iff_of_mem hxU, Scheme.mem_zeroLocus_iff]
  exact h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.basicOpen_appLE {X B : Scheme.{u}} (b : B ⟶ X) {U : X.Opens} {V : B.Opens} (h : V ≤ b ⁻¹ᵁ U)
    (k : Γ(X, U)) : B.basicOpen (b.appLE U V h k) = V ⊓ b ⁻¹ᵁ X.basicOpen k := by
  rw [Scheme.Hom.appLE, CommRingCat.comp_apply, Scheme.basicOpen_res, Scheme.preimage_basicOpen]

section
variable {X W B : Scheme.{u}} {b : B ⟶ X} {ν : W ⟶ B} {I : X.IdealSheafData} {U : X.affineOpens}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.preimage_basicOpen_le_chart (DB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.BlowupAffineCharts b I U) {a : Γ(X, U.1)} (ha : a ∈ I.ideal U) :
    (ν ≫ b) ⁻¹ᵁ X.basicOpen a ≤ ν ⁻¹ᵁ DB.Bc a := by
  rw [Scheme.Hom.comp_preimage]
  apply ν.preimage_mono
  rw [Scheme.preimage_basicOpen]
  exact DB.bo a ha

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.preimage_chart_inf_le (DB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.BlowupAffineCharts b I U) {a : Γ(X, U.1)} (ha : a ∈ I.ideal U) :
    ν ⁻¹ᵁ DB.Bc a ⊓ (ν ≫ b) ⁻¹ᵁ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.supportComplement I ≤ (ν ≫ b) ⁻¹ᵁ X.basicOpen a := by
  rintro y ⟨hya, hyO⟩
  have hyU : (ν ≫ b) y ∈ U.1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.preimage_chart_le_preimage DB a hya
  obtain ⟨k, hk, hyk⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.exists_of_mem_supportComplement hyU hyO
  obtain ⟨t, ht⟩ := DB.dvd a ha k hk
  have h1 : ν y ∈ B.basicOpen (b.appLE U.1 (DB.Bc a) (DB.le a) k) := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.basicOpen_appLE]
    exact ⟨hya, hyk⟩
  rw [← ht, Scheme.basicOpen_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.basicOpen_appLE] at h1
  exact h1.1.2

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.eq_zero_of_restrict_eq_zero {X W B : Scheme.{u}} {b : B ⟶ X} {ν : W ⟶ B} {I : X.IdealSheafData} (hb : _root_.Desingularization.Blowup.IsBlowupAlongIdealSheaf b I)
    [IsFinite ν] [IsReduced W] (UB : B.Opens) (hiso : IsIso (ν ∣_ UB))
    (hdense : Dense ((ν ⁻¹ᵁ UB : W.Opens) : Set W)) (hcov : ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1)
    (V : W.Opens) (c : Γ(W, V))
    (hc : W.presheaf.map (homOfLE (inf_le_left : V ⊓ (ν ≫ b) ⁻¹ᵁ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.supportComplement I ≤ V)).op c = 0) : c = 0 := by
  apply TopCat.Presheaf.section_ext W.sheaf
  intro x hx
  obtain ⟨U, hxU⟩ := hcov ((ν ≫ b) x)
  obtain ⟨DB⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.nonempty_blowupAffineCharts hb U
  obtain ⟨a, ha, hxa⟩ := DB.cov (I.ideal U : Set Γ(X, U.1)) (Ideal.span_eq _) (ν x) hxU
  have hWa : IsAffineOpen (ν ⁻¹ᵁ DB.Bc a) := (DB.aff a ha).preimage ν
  obtain ⟨f, hfle, hxf⟩ := hWa.exists_basicOpen_le (V := V ⊓ ν ⁻¹ᵁ DB.Bc a) ⟨x, hx, hxa⟩ hxa
  set aW : Γ(W, ν ⁻¹ᵁ DB.Bc a) := ν.app (DB.Bc a) (b.appLE U.1 (DB.Bc a) (DB.le a) a) with haW
  have hnzd : aW ∈ nonZeroDivisors _ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.app_mem_nonZeroDivisors ν UB hiso hdense (DB.aff a ha) _ (DB.nzd a ha)
  have := hWa.isLocalization_basicOpen f
  set aN := W.presheaf.map (homOfLE (W.basicOpen_le f)).op aW with haN
  have hnN : aN ∈ nonZeroDivisors Γ(W, W.basicOpen f) :=
    IsLocalization.map_nonZeroDivisors_le (Submonoid.powers f) Γ(W, W.basicOpen f) ⟨aW, hnzd, rfl⟩
  set cN := W.presheaf.map (homOfLE (hfle.trans inf_le_left)).op c with hcN
  have hle : W.basicOpen aN ≤ V ⊓ (ν ≫ b) ⁻¹ᵁ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.supportComplement I := by
    rw [haN, Scheme.basicOpen_res, haW, ← Scheme.preimage_basicOpen, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.basicOpen_appLE]
    rintro y ⟨hyf, hy1, hy2⟩
    exact ⟨(hfle hyf).1, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.basicOpen_le_supportComplement ha hy2⟩
  have key : W.presheaf.map (homOfLE (W.basicOpen_le aN)).op cN = 0 := by
    rw [hcN, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.restrict_restrict, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.restrict_restrict (inf_le_left : V ⊓ (ν ≫ b) ⁻¹ᵁ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.supportComplement I ≤ V) hle, hc, map_zero]
  have := (hWa.basicOpen f).isLocalization_basicOpen aN
  obtain ⟨⟨_, m, rfl⟩, hm⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers aN) _ cN).mp key
  have hc0 : cN = 0 := by
    have hp : aN ^ m ∈ nonZeroDivisors Γ(W, W.basicOpen f) := pow_mem hnN m
    exact (mem_nonZeroDivisors_iff_left.mp hp) cN hm
  change W.presheaf.germ _ x hx c = W.presheaf.germ _ x hx 0
  rw [map_zero, ← TopCat.Presheaf.germ_res_apply W.presheaf (homOfLE (hfle.trans inf_le_left)) x hxf c,
    ← hcN, hc0, map_zero]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.SupportComplementCharts
