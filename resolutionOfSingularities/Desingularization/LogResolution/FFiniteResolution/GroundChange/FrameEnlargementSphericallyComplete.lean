import Desingularization.LogResolution.FFiniteResolution.GroundChange.DependentGenerator
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.FrameEnlargementMatrix
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction Desingularization.LogResolution.DeckTransformations.PBasisPowerSpan

section
variable {p : ℕ} {E Pf κ : Type u} [NormedField E] [IsUltrametricDist E] [NormedField Pf] [IsUltrametricDist Pf]
  [Field κ] [CompleteSpace Pf]

theorem exists_frameEnlargement_of_sphericallyComplete (F : FrobeniusFiniteFrame p E κ) (ι : E →+* Pf) (hι : ∀ y, ‖ι y‖ = ‖y‖) (x : Fin F.m → Pf)
    (hsc : Desingularization.AbsorbingWords.SphericallyComplete (⊤ : Subfield E))
    (hfv : IsFrameValues p F ι x) (hind : IsPIndependentOverClosure p F ι x) (g : MvPolynomial (Fin F.m ⊕ Fin F.M1) κ) :
    ∃ (F' : FrobeniusFiniteFrame p E κ) (x' : Fin F'.m → Pf) (e : Fin F.m ↪ Fin F'.m) (e1 : Fin F.M1 ↪ Fin F'.M1)
      (ψ : Fin F'.m ⊕ Fin F'.M1 → MvPolynomial (Fin F.m ⊕ Fin F.M1) κ),
      FrameEnlargement F ι x F' x' e e1 ψ ∧ IsPIndependentOverClosure p F' ι x' ∧ ∃ i, ψ i = g := by
  obtain ⟨β, hβ⟩ := exists_best_approximation ι hι x hfv.2.1 hfv.2.2 hsc (evalPolynomialAtGenerators F ι x g)
  by_cases hd : evalPolynomialAtGenerators F ι x g - ∑ l, ι (β l) * x l = 0
  · exact exists_frameEnlargement_of_eval_eq_linear F ι hι x hfv hind g β (sub_eq_zero.1 hd)
  · exact exists_frameEnlargement_isPIndependentOverClosure F ι hι x hfv hind g β hβ hd

lemma coe_sumMap_refl {m M1 : ℕ} :
    ⇑((Function.Embedding.refl (Fin m)).sumMap (Function.Embedding.refl (Fin M1))) = id := by
  funext i
  rcases i with i | i <;> rfl

lemma sum_map_refl_apply {m M1 : ℕ} (i : Fin m ⊕ Fin M1) :
    Sum.map (Function.Embedding.refl (Fin m)) (Function.Embedding.refl (Fin M1)) i = i := by
  rcases i with i | i <;> rfl

theorem frameEnlargement_refl (F : FrobeniusFiniteFrame p E κ) (ι : E →+* Pf) (x : Fin F.m → Pf) (hfv : IsFrameValues p F ι x) :
    FrameEnlargement F ι x F x (Function.Embedding.refl _) (Function.Embedding.refl _) MvPolynomial.X where
  xe _ := rfl
  fv := hfv
  aacl := fun _ h => h
  eP := rfl
  eρ := rfl
  eal := rfl
  ej := ⟨rfl, fun _ => rfl⟩
  es0 := ⟨rfl, fun _ => rfl⟩
  ess := ⟨rfl, fun _ => rfl, fun b => (sum_map_refl_apply _).symm⟩
  ent := ⟨rfl, fun _ => rfl⟩
  ezero := rfl
  eM _ _ := rfl
  eM0 _ l'' hl := absurd ⟨l'', rfl⟩ hl
  ea _ _ := rfl
  ea0 _ l'' hl := absurd ⟨l'', rfl⟩ hl
  eτ := ⟨rfl, fun b => by
    change F.Tpol b = _
    rw [show (Sum.map ⇑(Function.Embedding.refl (Fin F.m)) ⇑(Function.Embedding.refl (Fin F.M1))) = id from
      funext sum_map_refl_apply, MvPolynomial.rename_id_apply]⟩
  ψX i := by rw [sum_map_refl_apply]
  ideal Q := by rw [MvPolynomial.aeval_X_left_apply]
  ealT c := by simp only [coe_sumMap_refl, rename_id_apply]
  ehXY i := by simp only [sum_map_refl_apply, coe_sumMap_refl, rename_id_apply]
  val i := (evalPolynomialAtGenerators_X F ι x i).symm

theorem exists_frameEnlargement_forall_mem_list (F : FrobeniusFiniteFrame p E κ) (ι : E →+* Pf) (hι : ∀ y, ‖ι y‖ = ‖y‖) (x : Fin F.m → Pf)
    (hsc : Desingularization.AbsorbingWords.SphericallyComplete (⊤ : Subfield E))
    (hfv : IsFrameValues p F ι x) (hind : IsPIndependentOverClosure p F ι x) (L : List (MvPolynomial (Fin F.m ⊕ Fin F.M1) κ)) :
    ∃ (F' : FrobeniusFiniteFrame p E κ) (x' : Fin F'.m → Pf) (e : Fin F.m ↪ Fin F'.m) (e1 : Fin F.M1 ↪ Fin F'.M1)
      (ψ : Fin F'.m ⊕ Fin F'.M1 → MvPolynomial (Fin F.m ⊕ Fin F.M1) κ),
      FrameEnlargement F ι x F' x' e e1 ψ ∧ IsPIndependentOverClosure p F' ι x' ∧ ∀ g ∈ L, ∃ i, ψ i = g := by
  induction L with
  | nil => exact ⟨F, x, _, _, _, frameEnlargement_refl F ι x hfv, hind, fun g hg => absurd hg List.not_mem_nil⟩
  | cons g L ih =>
    obtain ⟨F1, x1, e, e1, ψ, h1, ind1, hL⟩ := ih
    obtain ⟨F2, x2, e', e1', ψ', h2, ind2, i, hi⟩ :=
      exists_frameEnlargement_of_sphericallyComplete F1 ι hι x1 hsc h1.fv ind1 (MvPolynomial.rename (Sum.map e e1) g)
    refine ⟨F2, x2, _, _, _, FrameEnlargement.trans h1 h2 (fun y => (hι y).le) hfv.2.1, ind2, fun g' hg' => ?_⟩
    rcases List.mem_cons.1 hg' with rfl | hg'
    · exact ⟨i, by simp only [hi, aeval_rename_of_frameEnlargement h1]⟩
    · obtain ⟨j, hj⟩ := hL g' hg'
      exact ⟨Sum.map e' e1' j, by simp only [h2.ψX, MvPolynomial.aeval_X, hj]⟩

end

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.FrameEnlargementMatrix
