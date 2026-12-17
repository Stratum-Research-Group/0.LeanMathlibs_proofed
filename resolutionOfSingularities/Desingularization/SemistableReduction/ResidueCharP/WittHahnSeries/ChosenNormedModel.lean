import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.SphericalCompletenessDefs

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
namespace TeichmullerSeries

@[reducible] noncomputable def chosenModel (hM : RingModelExists.{u}) (p : ℕ) [Fact p.Prime] (e : ℝ) [he : Fact (0 < e)] (R : Type u) [CommRing R] [CharP R p]
    [PerfectRing R p] : RingModel p e R :=
  (hM p e he.out R).some

@[reducible] def fieldOfInv {K : Type u} [CommRing K] (inv : K → K) (h1 : ∃ x y : K, x ≠ y) (h2 : ∀ a : K, a ≠ 0 → a * inv a = 1) (h3 : inv 0 = 0) :
    Field K :=
  { ‹CommRing K› with
    inv := inv
    exists_pair_ne := h1
    mul_inv_cancel := h2
    inv_zero := h3
    nnqsmul := _
    nnqsmul_def := fun _ _ => rfl
    qsmul := _
    qsmul_def := fun _ _ => rfl }

@[reducible] def normedFieldOfNorm {K : Type u} [Field K] (ms : MetricSpace K) (n : Norm K) (h1 : ∀ x y : K, dist x y = ‖-x + y‖)
    (h2 : ∀ x y : K, ‖x * y‖ = ‖x‖ * ‖y‖) : NormedField K :=
  { ‹Field K›, ms, n with
    dist_eq := h1
    norm_mul := h2 }

open Classical in
@[reducible] noncomputable def NormedFieldModel.rebase {p : ℕ} [Fact p.Prime] {e : ℝ} {κ : Type u} [Field κ] [CharP κ p] [PerfectRing κ p] (M : RingModel p e κ)
    (m : NormedFieldModel p e κ) (h : @NormedFieldModel.instRingModelOfNormedFieldModel p _ e κ _ _ _ m = M) : NormedFieldModel p e κ :=
  { toNormedField := @normedFieldOfNorm _ (@fieldOfInv _ M.toCommRing m.toNormedField.toField.inv m.toNormedField.toField.exists_pair_ne
        (by subst h; exact m.toNormedField.toField.mul_inv_cancel) (by subst h; exact m.toNormedField.toField.inv_zero))
      m.toNormedField.toMetricSpace m.toNormedField.toNorm (by subst h; exact m.toNormedField.dist_eq)
      (by subst h; exact m.toNormedField.norm_mul)
    red := M.red
    red_teichmullerSeries := M.red_teichmullerSeries
    ker_red := M.ker_red
    norm_def := by subst h; exact m.norm_def }

@[reducible] noncomputable def chosenNormedModel (hM : RingModelExists.{u}) (hU : RingModelSubsingleton.{u}) (hF : ExistsNormedFieldStructure.{u}) (p : ℕ) [Fact p.Prime] (e : ℝ) [he : Fact (0 < e)]
    (κ : Type u) [Field κ] [CharP κ p] [PerfectRing κ p] : NormedFieldModel p e κ :=
  NormedFieldModel.rebase (chosenModel hM p e κ) (hF p e he.out κ).some ((hU p e he.out κ).elim _ _)

theorem instRingModelOfNormedFieldModel_chosenNormedModel (hM : RingModelExists.{u}) (hU : RingModelSubsingleton.{u}) (hF : ExistsNormedFieldStructure.{u}) (p : ℕ) [Fact p.Prime] (e : ℝ) [Fact (0 < e)]
    (κ : Type u) [Field κ] [CharP κ p] [PerfectRing κ p] :
    @NormedFieldModel.instRingModelOfNormedFieldModel p _ e κ _ _ _ (chosenNormedModel hM hU hF p e κ) = chosenModel hM p e κ := rfl

end TeichmullerSeries
end Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
