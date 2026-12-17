import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DifferentialStratification.CotangentIndependence
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DifferentialStratification.StratificationData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.PurityAndTransverseElements
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DifferentialStratification.SpreadingGerms
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing TopologicalSpace

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DifferentialStratification.exists_sections_spreading_germs {V : Scheme.{u}} (I : V.IdealSheafData) (x : V) {c : ℕ} (e : Fin c → V.presheaf.stalk x)
    (he : ∀ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DifferentialStratification.IsGermOfIdealSection V I x (e i)) :
    ∃ (W : V.affineOpens) (hx : x ∈ W.1) (s : Fin c → Γ(V, W.1)),
      (∀ i, s i ∈ I.ideal W) ∧ ∀ i, V.presheaf.germ W.1 x hx (s i) = e i := by
  choose W hxW s hs hse using he
  let U : Set V := ⋂ i, ((W i).1 : Set V)
  have hxU : x ∈ U := Set.mem_iInter.2 hxW
  have hUo : IsOpen U := isOpen_iInter_of_finite (fun i => (W i).1.2)
  obtain ⟨_, ⟨W0, hW0, rfl⟩, hx0, hle⟩ := V.isBasis_affineOpens.exists_subset_of_mem_open hxU hUo
  let W1 : V.affineOpens := ⟨W0, hW0⟩
  have hle' : ∀ i, W1 ≤ W i := fun i y hy => Set.mem_iInter.1 (hle hy) i
  refine ⟨W1, hx0, fun i => V.presheaf.map (homOfLE (hle' i)).op (s i), fun i => ?_, fun i => ?_⟩
  · rw [← I.map_ideal (hle' i)]
    exact Ideal.mem_map_of_mem _ (hs i)
  · show V.presheaf.germ W1.1 x hx0 (V.presheaf.map (homOfLE (hle' i)).op (s i)) = e i
    rw [← hse i]
    exact TopCat.Presheaf.germ_res_apply V.presheaf (homOfLE (hle' i) : W1.1 ⟶ (W i).1) x hx0 (s i)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DifferentialStratification.differential_data_of_independent_cotangents {V : Scheme.{u}} {ι : Type} (B : ι → Set V) (I : V.IdealSheafData) (c : ℕ) (x : V)
    (hreg : IsRegularLocalRing (V.presheaf.stalk x)) (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DifferentialStratification.HasIndependentCotangents V B I c x) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.HasTransverseElements V B I c x := by
  obtain ⟨e, he, hφ⟩ := h
  obtain ⟨W, hx, s, hs, hse⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DifferentialStratification.exists_sections_spreading_germs I x e he
  refine ⟨W, hx, s, hs, fun m z σ hcol => ?_⟩
  obtain ⟨S, _, _, φ, hloc, hz0, hli⟩ := hφ m z σ hcol
  obtain ⟨hzspan, hdim, hσ, -⟩ := hcol
  have : Finite {n : ι // x ∈ B n} := Finite.of_injective σ hσ
  have : Fintype {n : ι // x ∈ B n} := Fintype.ofFinite _
  have hzli := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DifferentialStratification.cotangent_linearIndependent_of_span_maximalIdeal z hzspan hdim
  have hzm : ∀ i, z i ∈ maximalIdeal _ := fun i => hzspan ▸ Ideal.subset_span ⟨i, rfl⟩
  have hgoal := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DifferentialStratification.cotangent_linearIndependent_sum_of_map φ (fun n => z (σ n)) e (fun n => hzm _) (hzli.comp σ hσ) hz0 hli
  convert hgoal using 3 with k
  rcases k with n | i
  · rfl
  · simp [hse i]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DifferentialStratification.SpreadingGerms
