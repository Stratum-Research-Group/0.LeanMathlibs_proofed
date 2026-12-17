import Desingularization.SemistableReduction.SeriesFamilies.CubeCodim
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.CubeDominatedPoints
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.BallFamilies.CubeCodimension
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.cubeCodimLE_of_codIffCodAtEveryPoint (hCod : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CodIffCodAtEveryPoint k) (hRM : RankInMap k) (hRA : RankInRenameAddVariables k) (hWC : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CubeWordsLift k)
    (hB : BirationalAlgebra.SubalgebraSpectrumProperties k) (hV : BirationalAlgebra.NormalVarietyProperties k) : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CubeCodimLE k := by
  intro A B i ι _ v N hc m hA
  rw [hCod B m]
  intro z' hz'
  obtain ⟨R, hR, hd, hloc, hvz, hpow⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CubeCodimension.exists_dominated_point_of_isCube hB hc hz'
  obtain ⟨l, hl, ρ, n, u, n', u', htr, hw, hrank⟩ := (hCod A m).1 hA R hR
  obtain ⟨l', hl', e, e', he, he', hdisj, hτ, hτv⟩ := hWC A B i ι v N hc z' hz' R hR hd l hl
  have hr1 := hRM i R z' hd hloc _ _ hrank
  have hr2 := hRA z' e (e' ∘ (Fintype.equivFin ι).symm) he
    (he'.comp (Fintype.equivFin ι).symm.injective)
    (fun x a => hdisj x _) hloc _ _ hr1
  refine ⟨l', hl', ρ + Fintype.card ι,
    Fin.append (fun j => i (n j)) (fun a => v ((Fintype.equivFin ι).symm a)),
    Fin.append (fun j => i (u j)) (fun _ => 1), Fin.append (fun j => i (n' j)) (fun _ => 1),
    Fin.append (fun j => i (u' j)) (fun _ => 1), ?_, ?_, ?_⟩
  · calc Algebra.trdeg k B.K ≤ Algebra.trdeg k A.K + Fintype.card ι := trdeg_le_trdeg_add_card i v hc.gen
      _ ≤ ((ρ + m : ℕ) : Cardinal) + Fintype.card ι := by gcongr
      _ = ((ρ + Fintype.card ι + m : ℕ) : Cardinal) := by push_cast; ring
  · intro j
    refine Fin.addCases (fun j => ?_) (fun a => ?_) j
    · simp only [Fin.append_left]
      obtain ⟨hn, hn', hu, hu', hU, hU'⟩ := hw j
      refine ⟨_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CubeCodimension.map_mem_mono_pull_of_isCube hV hc hR hd hloc hn, _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CubeCodimension.map_mem_mono_pull_of_isCube hV hc hR hd hloc hn', hd.1 ⟨_, hu, rfl⟩,
        hd.1 ⟨_, hu', rfl⟩, ?_, ?_⟩
      · rw [hτ]; exact hasUnitCoeff_rename_map i he R z' hd.1 _ hU
      · rw [hτ]; exact hasUnitCoeff_rename_map i he R z' hd.1 _ hU'
    · simp only [Fin.append_right]
      refine ⟨_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CubeCodimension.cubeCoord_mem_mono_pull hV hc hR hd hloc _ (hvz _) (hpow _), _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CubeCodimension.one_mem_mono_pull hV hc z', z'.one_mem,
        z'.one_mem, ?_, ?_⟩
      · rw [composeList_expand_one]; exact hasUnitCoeff_one z'
      · rw [composeList_expand_one]; exact hasUnitCoeff_one z'
  · convert hr2 using 1
    · funext j
      refine Fin.addCases (fun j => ?_) (fun a => ?_) j
      · simp only [Fin.append_left]
        exact C_inv_mul_map_mul_eq_rename_map i e _ _ hτ (n j) (u j)
      · simp only [Fin.append_right, Function.comp_apply]
        exact C_inv_mul_mul_one_eq_one_add_X _ _ _ (hc.indep.ne_zero _) (hτv _)
    · funext j
      refine Fin.addCases (fun j => ?_) (fun a => ?_) j
      · simp only [Fin.append_left]
        exact C_inv_mul_map_mul_eq_rename_map i e _ _ hτ (n' j) (u' j)
      · simp only [Fin.append_right]
        rw [mul_one, composeList_expand_one, inv_one, map_one, one_mul]
end Desingularization.SemistableReduction.BallFamilies
