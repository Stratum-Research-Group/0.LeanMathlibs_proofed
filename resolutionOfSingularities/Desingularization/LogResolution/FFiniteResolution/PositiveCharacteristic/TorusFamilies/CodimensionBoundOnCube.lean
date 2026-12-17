import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.AdjoinTranscendenceDegree
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CubeRenameCoefficients
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CubeMonomialPullback
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubePullbackMonomials
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem exists_lift_presentations_of_mem {ι : Type} {i : K →ₐ[k] K'} {v : ι → K'} {V : BirationalSpace k K} {V' : BirationalSpace k K'}
    {M : List (PresentationFamily V)} {M' : List (PresentationFamily V')} (h : LiftsFamilies i v M M') {m : PresentationFamily V} (hm : m ∈ M) :
    ∃ m' ∈ M', ∀ R' ∈ V', ∀ p ∈ m.presentationsAt (R'.comap i), ∃ p' ∈ m'.presentationsAt R', InducesFixingVariables i v p p' := by
  induction h with
  | nil => simp at hm
  | cons hmm' _ ih =>
    rcases List.mem_cons.1 hm with rfl | hm
    · exact ⟨_, List.mem_cons_self .., fun R' hR' => (hmm' R' hR').2⟩
    · obtain ⟨m', hm', h⟩ := ih hm
      exact ⟨m', List.mem_cons_of_mem _ hm', h⟩

theorem mem_presentationsAt_of_dominates {V : BirationalSpace k K} (M : PresentationFamily V) {R R' : Subalgebra k K} (h : Dominates R' R)
    {p : LocalPresentation k K} (hp : p ∈ M.presentationsAt R) : p ∈ M.presentationsAt R' := by
  obtain ⟨j, rfl, R₀, hR₀, hd⟩ := hp
  exact ⟨j, rfl, R₀, hR₀, dominates_trans h hd⟩
end

variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem codimLEOnCube_of_codimLEIffRankEverywhere (hCod : CodimLEIffRankEverywhere k) (hRM : RatiosAlgIndependentMap k) (hRA : RatiosAlgIndependentAppendVariables k) (hWC : CubeWordsExist k)
    (hB : BirationalSubalgebras.SubalgebraSpecProperties k) (hV : BirationalSubalgebras.VarietyProperties k) : CodimLEOnCube k := by
  intro A B i ι _ v N hc m hA
  rw [hCod B m]
  intro z' hz'
  obtain ⟨R, hR, hd, hloc, hvz, hpow⟩ := exists_mem_space_dominated_of_isCube hB hc hz'
  rcases (hCod A m).1 hA R hR with hU | ⟨l, hl, ρ, n, u, n', u', htr, hw, hrank⟩
  · obtain ⟨mm, hmm, p, hp, hpU⟩ := hU
    obtain ⟨m', hm', hlift⟩ := exists_lift_presentations_of_mem hc.lifts hmm
    obtain ⟨p', hp', hind⟩ := hlift z' hz' p (mem_presentationsAt_of_dominates mm (dominates_comap i R z' hd) hp)
    obtain ⟨-, -, ⟨hT, hT'⟩, -⟩ := hind.1
    refine Or.inl ⟨m', hm', p', hp', ?_⟩
    rw [hT']
    exact isUnitIn_map i R z' hd.1 _ hpU
  right
  obtain ⟨l', hl', e, e', he, he', hdisj, hτ, hτv⟩ := hWC A B i ι v N hc z' hz' R hR hd l hl
  have hr1 := hRM i R z' hd hloc _ _ hrank
  have hr2 := hRA z' e (e' ∘ (Fintype.equivFin ι).symm) he (he'.comp (Fintype.equivFin ι).symm.injective)
    (fun x a => hdisj x _) hloc _ _ hr1
  refine ⟨l', hl', ρ + Fintype.card ι, Fin.append (fun j => i (n j)) (fun a => v ((Fintype.equivFin ι).symm a)),
    Fin.append (fun j => i (u j)) (fun _ => 1), Fin.append (fun j => i (n' j)) (fun _ => 1),
    Fin.append (fun j => i (u' j)) (fun _ => 1), ?_, ?_, ?_⟩
  · calc Algebra.trdeg k B.K ≤ Algebra.trdeg k A.K + Fintype.card ι := trdeg_le_trdeg_add_card i v hc.gen
      _ ≤ ((ρ + m : ℕ) : Cardinal) + Fintype.card ι := by gcongr
      _ = ((ρ + Fintype.card ι + m : ℕ) : Cardinal) := by push_cast; ring
  · intro j
    refine Fin.addCases (fun j => ?_) (fun a => ?_) j
    · simp only [Fin.append_left]
      obtain ⟨hn, hn', hu, hu', hU, hU'⟩ := hw j
      refine ⟨map_mem_monomials_pullback_of_isCube hV hc hR hd hloc hn, map_mem_monomials_pullback_of_isCube hV hc hR hd hloc hn', hd.1 ⟨_, hu, rfl⟩,
        hd.1 ⟨_, hu', rfl⟩, ?_, ?_⟩
      · rw [hτ]; exact hasUnitCoeff_rename_map i he R z' hd.1 _ hU
      · rw [hτ]; exact hasUnitCoeff_rename_map i he R z' hd.1 _ hU'
    · simp only [Fin.append_right]
      refine ⟨mem_monomials_pullback_of_isCube hV hc hR hd hloc _ (hvz _) (hpow _), one_mem_monomials_pullback hV hc z', z'.one_mem, z'.one_mem, ?_, ?_⟩
      · rw [word_apply_one]; exact hasUnitCoeff_one z'
      · rw [word_apply_one]; exact hasUnitCoeff_one z'
  · convert hr2 using 1
    · funext j
      refine Fin.addCases (fun j => ?_) (fun a => ?_) j
      · simp only [Fin.append_left]
        exact C_inv_mul_apply_eq_rename_map i e _ _ hτ (n j) (u j)
      · simp only [Fin.append_right, Function.comp_apply]
        exact C_inv_mul_eq_one_add_X _ _ _ (hc.indep.ne_zero _) (hτv _)
    · funext j
      refine Fin.addCases (fun j => ?_) (fun a => ?_) j
      · simp only [Fin.append_left]
        exact C_inv_mul_apply_eq_rename_map i e _ _ hτ (n' j) (u' j)
      · simp only [Fin.append_right]
        rw [mul_one, word_apply_one, inv_one, map_one, one_mul]
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
