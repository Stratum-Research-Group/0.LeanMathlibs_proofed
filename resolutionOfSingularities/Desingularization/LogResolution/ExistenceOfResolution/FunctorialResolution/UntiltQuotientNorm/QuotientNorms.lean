import Desingularization.HironakaResolution.Blowup.AffineBlowupCartier
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.NormSets
import Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.AffineIdealSheaves
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.QuotientNorms
open AlgebraicGeometry CategoryTheory NNReal

universe u

section

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (ξ : WittVector p O) (y : WittVector p O ⧸ Ideal.span {ξ}) : ℝ≥0 :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (Classical.choose (Ideal.Quotient.mk_surjective y))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm_mk (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (ξ x : WittVector p O) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm V ξ (Ideal.Quotient.mk _ x) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ x :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.norm_congr_mod V ξ (Ideal.Quotient.eq.mp (Classical.choose_spec (Ideal.Quotient.mk_surjective
    (Ideal.Quotient.mk (Ideal.span {ξ}) x))))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm_add_le (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (ξ : WittVector p O) (a b : WittVector p O ⧸ Ideal.span {ξ}) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm V ξ (a + b) ≤ max (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm V ξ a) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm V ξ b) := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [← map_add, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm_mk, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm_mk, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm_mk]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.norm_add_le V ξ x y

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm_mul_le (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (ξ : WittVector p O) (a b : WittVector p O ⧸ Ideal.span {ξ}) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm V ξ (a * b) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm V ξ b := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [← map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm_mk, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm_mk]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.norm_mul_le V ξ x y

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm_le_one (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (ξ : WittVector p O) (a : WittVector p O ⧸ Ideal.span {ξ}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm V ξ a ≤ 1 := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm_mk]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.norm_le_one V ξ x

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.sSup_image_map_eq_sSup_image {R T : Type u} [CommRing R] [CommRing T] (ν : T → ℝ)
    (hadd : ∀ a b, ν (a + b) ≤ max (ν a) (ν b)) (hmul : ∀ a b, ν (a * b) ≤ ν b) (h1 : ∀ a, ν a ≤ 1)
    (f : R →+* T) (I : Ideal R) :
    sSup (ν '' ((I.map f : Ideal T) : Set T)) = sSup (ν '' (f '' (I : Set R))) := by
  have hne : (ν '' (f '' (I : Set R))).Nonempty := ⟨_, _, ⟨0, I.zero_mem, rfl⟩, rfl⟩
  have hbdd : BddAbove (ν '' (f '' (I : Set R))) := ⟨1, by rintro _ ⟨y, _, rfl⟩; exact h1 y⟩
  have hbdd' : BddAbove (ν '' ((I.map f : Ideal T) : Set T)) := ⟨1, by rintro _ ⟨y, _, rfl⟩; exact h1 y⟩
  apply le_antisymm
  · refine csSup_le ⟨_, 0, (I.map f).zero_mem, rfl⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    have hy' : y ∈ Ideal.span (f '' (I : Set R)) := hy
    clear hy
    induction hy' using Submodule.span_induction with
    | mem x hx => exact le_csSup hbdd ⟨x, hx, rfl⟩
    | zero => exact le_csSup hbdd ⟨0, ⟨0, I.zero_mem, map_zero f⟩, rfl⟩
    | add x z _ _ hx hz => exact (hadd x z).trans (max_le hx hz)
    | smul a x _ hx => exact (hmul a x).trans hx
  · exact csSup_le_csSup hbdd' hne (Set.image_mono (fun y hy => by
      obtain ⟨x, hx, rfl⟩ := hy
      exact Ideal.mem_map_of_mem f hx))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.globalIdealOfSpec_idealSheafOfIdeal {R : Type u} [CommRing R] (I : Ideal R) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (_root_.Desingularization.Blowup.specIdealSheaf I) = (I : Set R) := by
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.topAffineOpen]
  rw [_root_.Desingularization.Blowup.specIdealSheaf_ideal_top]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hle : Ideal.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom I ≤
        Ideal.comap (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom I := by
      rw [Ideal.map_le_iff_le_comap, Ideal.comap_comap, ← CommRingCat.hom_comp, Iso.inv_hom_id,
        CommRingCat.hom_id, Ideal.comap_id]
    exact hle hy
  · intro hx
    refine ⟨(Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom x, Ideal.mem_map_of_mem _ hx, ?_⟩
    show ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ (Scheme.ΓSpecIso (CommRingCat.of R)).hom).hom x = x
    rw [Iso.inv_hom_id]
    rfl

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.QuotientNorms
