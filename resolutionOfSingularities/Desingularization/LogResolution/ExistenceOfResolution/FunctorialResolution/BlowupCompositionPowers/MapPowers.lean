import Desingularization.HironakaResolution.Blowup.AffineBlowup
import Desingularization.HironakaResolution.Blowup.AffineBlowupCartier
import Desingularization.HironakaResolution.Blowup.AffineBlowupChartPreimages
import Desingularization.HironakaResolution.Blowup.AffineBlowupUniversal
import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCompositionPowers.ChartRingPowers
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCompositionPowers.IdentityChartPullback
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCompositionPowers.MapPowers
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCompositionPowers.exists_pow_mul_mem_of_mem_map {X W : Scheme.{u}} (π : W ⟶ X) (I : X.IdealSheafData) (hπ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong π I)
    {U : X.Opens} (hU : IsAffineOpen U) (M : W.IdealSheafData) (d : ℕ) (hM : M ≤ (I.comap π) ^ d)
    (a : ↥(I.ideal ⟨U, hU⟩)) {r : Γ(X, U)} (hr : r ∈ (M.map π).ideal ⟨U, hU⟩) :
    ∃ N : ℕ, (a : Γ(X, U)) ^ N * r ∈ (I.ideal ⟨U, hU⟩) ^ (N + d) := by
  let ρ : _root_.Desingularization.Blowup.affineBlowup (I.ideal ⟨U, hU⟩) ⟶ X := _root_.Desingularization.Blowup.AffineBlowup.toSpec (I.ideal ⟨U, hU⟩) ≫ hU.fromSpec
  have hEC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (I.comap ρ) := by
    rw [Scheme.IdealSheafData.comap_comp, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCompositionPowers.comap_fromSpec_eq_specIdealSheaf I hU]
    exact (_root_.Desingularization.Blowup.isBlowupAlongIdealSheaf_affineBlowup_toSpec (I.ideal ⟨U, hU⟩)).1
  obtain ⟨ℓ, hℓ, -⟩ := hπ.2 _ ρ hEC
  have hle : (M.map π).comap ρ ≤ (I.comap ρ) ^ d := by
    rw [← hℓ, Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp,
      ← _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow]
    exact Scheme.IdealSheafData.comap_mono ℓ
      ((Scheme.IdealSheafData.comap_map_le M π).trans hM)
  have hle' : (_root_.Desingularization.Blowup.specIdealSheaf ((M.map π).ideal ⟨U, hU⟩)).comap (𝟙 _ ≫ _root_.Desingularization.Blowup.AffineBlowup.toSpec (I.ideal ⟨U, hU⟩)) ≤
      ((_root_.Desingularization.Blowup.specIdealSheaf (I.ideal ⟨U, hU⟩)).comap (𝟙 _ ≫ _root_.Desingularization.Blowup.AffineBlowup.toSpec (I.ideal ⟨U, hU⟩))) ^ d := by
    rw [Category.id_comp, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCompositionPowers.comap_fromSpec_eq_specIdealSheaf I hU, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCompositionPowers.comap_fromSpec_eq_specIdealSheaf (M.map π) hU,
      ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp]
    exact hle
  let V : (_root_.Desingularization.Blowup.affineBlowup (I.ideal ⟨U, hU⟩)).affineOpens :=
    ⟨_root_.Desingularization.Blowup.affineBlowupChart (I.ideal ⟨U, hU⟩) a ''ᵁ ⊤, (isAffineOpen_top _).image_of_isOpenImmersion _⟩
  have hV : (V : (_root_.Desingularization.Blowup.affineBlowup (I.ideal ⟨U, hU⟩)).Opens) ≤ (𝟙 (_root_.Desingularization.Blowup.affineBlowup (I.ideal ⟨U, hU⟩))) ⁻¹ᵁ (_root_.Desingularization.Blowup.affineBlowupChart (I.ideal ⟨U, hU⟩) a ''ᵁ ⊤) :=
    fun x hx => hx
  set σ := _root_.Desingularization.Blowup.sectionsRingHom (𝟙 _ ≫ _root_.Desingularization.Blowup.AffineBlowup.toSpec (I.ideal ⟨U, hU⟩)) (V : (_root_.Desingularization.Blowup.affineBlowup (I.ideal ⟨U, hU⟩)).Opens)
  let φ := _root_.Desingularization.Blowup.chartSectionsRingHom (I.ideal ⟨U, hU⟩) (𝟙 _) a V.1 hV
  have hσ : σ = φ.comp (_root_.Desingularization.Blowup.chartRingHom (I.ideal ⟨U, hU⟩) a) := by
    ext y; exact (_root_.Desingularization.Blowup.chartSectionsRingHom_chartRingHom (I.ideal ⟨U, hU⟩) (𝟙 _) a V.1 hV y).symm
  have h1 : σ r ∈ ((I.ideal ⟨U, hU⟩).map σ) ^ d := by
    have h2 := hle' V
    rw [Scheme.IdealSheafData.ideal_pow, Pi.pow_apply, _root_.Desingularization.Blowup.comap_specIdealSheaf_ideal,
      _root_.Desingularization.Blowup.comap_specIdealSheaf_ideal] at h2
    exact h2 (Ideal.mem_map_of_mem σ hr)
  have hmapI : (I.ideal ⟨U, hU⟩).map σ = Ideal.span {σ (a : Γ(X, U))} := by
    rw [hσ, ← Ideal.map_map, _root_.Desingularization.Blowup.map_chartRingHom_eq_span_singleton, Ideal.map_span, Set.image_singleton]
    rfl
  rw [hmapI, Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at h1
  obtain ⟨s, hs⟩ := h1
  have hφ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCompositionPowers.chartPullback_id_bijective (I.ideal ⟨U, hU⟩) a hV
  obtain ⟨t, ht⟩ := hφ.2 s
  have e1 : ∀ y, φ (_root_.Desingularization.Blowup.chartRingHom (I.ideal ⟨U, hU⟩) a y) = σ y := fun y => by rw [hσ]; rfl
  have h3 : _root_.Desingularization.Blowup.chartRingHom (I.ideal ⟨U, hU⟩) a r = _root_.Desingularization.Blowup.chartRingHom (I.ideal ⟨U, hU⟩) a (a : Γ(X, U)) ^ d * t := by
    apply hφ.1
    calc φ (_root_.Desingularization.Blowup.chartRingHom (I.ideal ⟨U, hU⟩) a r) = σ r := e1 r
      _ = φ t * σ (a : Γ(X, U)) ^ d := by rw [ht]; exact hs.symm
      _ = φ (_root_.Desingularization.Blowup.chartRingHom (I.ideal ⟨U, hU⟩) a (a : Γ(X, U)) ^ d * t) := by
        rw [φ.map_mul, φ.map_pow, e1, mul_comm]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCompositionPowers.exists_pow_mul_mem_of_chartRingHom_eq (I.ideal ⟨U, hU⟩) a h3

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCompositionPowers.MapPowers
