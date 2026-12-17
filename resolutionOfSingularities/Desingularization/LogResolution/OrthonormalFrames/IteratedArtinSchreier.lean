import Desingularization.LogResolution.OrthonormalFrames.TaylorSubstitution
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.DeckTransformations.ArtinSchreierIteration

section
variable {j : ℕ} {P : Type u} [NormedField P] (O : Subalgebra P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))

def CoeffsMem (F : IteratedSeries j P) : Prop := ∀ I, coeff I F ∈ O

noncomputable def inclusionHom : O →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := (O.val : O →ₐ[P] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P).toRingHom

lemma inclusionHom_apply (f : O) : inclusionHom O f = (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := rfl

open scoped Classical in
noncomputable def liftCoeffs (F : IteratedSeries j P) : MvPowerSeries (Fin j) O :=
  fun I => if h : coeff I F ∈ O then ⟨coeff I F, h⟩ else 0

lemma coeff_liftCoeffs {F : IteratedSeries j P} {I : Fin j →₀ ℕ} (h : coeff I F ∈ O) :
    coeff I (liftCoeffs O F) = ⟨coeff I F, h⟩ := by
  classical
  show (if h : coeff I F ∈ O then (⟨coeff I F, h⟩ : O) else 0) = _
  rw [dif_pos h]

lemma map_inclusionHom_liftCoeffs {F : IteratedSeries j P} (h : CoeffsMem O F) : map (inclusionHom O) (liftCoeffs O F) = F := by
  ext I : 1
  rw [coeff_map, coeff_liftCoeffs O (h I), inclusionHom_apply]

lemma liftCoeffs_map_inclusionHom (G : MvPowerSeries (Fin j) O) : liftCoeffs O (map (inclusionHom O) G) = G := by
  ext I : 1
  have h : coeff I (map (inclusionHom O) G) ∈ O := by rw [coeff_map]; exact (coeff I G).2
  rw [coeff_liftCoeffs O h]
  apply Subtype.ext
  show coeff I (map (inclusionHom O) G) = _
  rw [coeff_map, inclusionHom_apply]

variable {Q : Type u} [NormedField Q] (ξ : O →+* Q)

noncomputable def pushCoeffs (F : IteratedSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q := map ξ (liftCoeffs O F)

lemma coeff_pushCoeffs {F : IteratedSeries j P} {I : Fin j →₀ ℕ} (h : coeff I F ∈ O) :
    coeff I (pushCoeffs O ξ F) = ξ ⟨coeff I F, h⟩ := by
  rw [pushCoeffs, coeff_map, coeff_liftCoeffs O h]

theorem coeffsMem_subst_and_pushCoeffs_subst {D : Fin j → IteratedSeries j P} (hD0 : ∀ a, constantCoeff (D a) = 0) (hD : ∀ a, CoeffsMem O (D a))
    {G : IteratedSeries j P} (hG : CoeffsMem O G) :
    CoeffsMem O (subst D G) ∧ pushCoeffs O ξ (subst D G) = subst (fun a => pushCoeffs O ξ (D a)) (pushCoeffs O ξ G) := by
  have hDO0 : ∀ a, constantCoeff (liftCoeffs O (D a)) = 0 := fun a => by
    apply Subtype.ext
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_liftCoeffs O (hD a 0)]
    simpa using hD0 a
  have hs := hasSubst_of_constantCoeff_zero hDO0
  have e1 : map (inclusionHom O) (subst (fun a => liftCoeffs O (D a)) (liftCoeffs O G)) = subst D G := by
    rw [map_subst hs, map_inclusionHom_liftCoeffs O hG]
    congr 1
    funext a
    exact map_inclusionHom_liftCoeffs O (hD a)
  have hin : CoeffsMem O (subst D G) := fun I => by
    rw [← e1, coeff_map, inclusionHom_apply]; exact (coeff I (subst (fun a => liftCoeffs O (D a)) (liftCoeffs O G))).2
  refine ⟨hin, ?_⟩
  have e2 : liftCoeffs O (subst D G) = subst (fun a => liftCoeffs O (D a)) (liftCoeffs O G) := by
    rw [← e1, liftCoeffs_map_inclusionHom]
  rw [pushCoeffs, e2, map_subst hs]
  rfl

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] {p : ℕ} [hp : Fact p.Prime] [CharP P p]

lemma charP_iteratedSeries : CharP (IteratedSeries j P) p :=
  charP_of_injective_ringHom (f := (C : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →+* IteratedSeries j P).comp (C : P →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
    (fun a b h => by simpa using congrArg (fun F => constantCoeff (constantCoeff F)) h) p

variable (p) in
noncomputable def artinSchreierIterated (a : Fin j) (π : P) : Fin j → IteratedSeries j P :=
  fun b => if b = a then X b ^ p - C (C (π ^ (p - 1))) * X b else X b

lemma constantCoeff_artinSchreierIterated (a : Fin j) (π : P) (b : Fin j) : constantCoeff (artinSchreierIterated p a π b) = 0 := by
  unfold artinSchreierIterated; split_ifs <;> simp [hp.out.ne_zero]

lemma constantCoeff_artinSchreierSubst (a : Fin j) (π : P) (b : Fin j) : constantCoeff (FiberSystems.artinSchreierSubst p a π b : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 0 := by
  unfold FiberSystems.artinSchreierSubst; split_ifs <;> simp [hp.out.ne_zero]

lemma taylor_artinSchreierSubst (a : Fin j) (π : P) (b : Fin j) :
    taylor (FiberSystems.artinSchreierSubst p a π b : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = C (FiberSystems.artinSchreierSubst p a π b : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) + artinSchreierIterated p a π b := by
  have := charP_iteratedSeries (j := j) (P := P) (p := p)
  unfold FiberSystems.artinSchreierSubst artinSchreierIterated
  split_ifs
  · rw [← taylorHom_apply, map_sub, map_pow, map_mul, taylorHom_apply, taylorHom_apply, taylor_X, taylor_C, add_pow_char,
      map_sub, map_pow, map_mul]
    simp only [map_pow]
    ring
  · rw [taylor_X]

lemma map_substHom_artinSchreierIterated {B : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hB0 : ∀ a, constantCoeff (B a) = 0) (a : Fin j) (π : P) (b : Fin j) :
    map (substHom hB0) (artinSchreierIterated p a π b) = artinSchreierIterated p a π b := by
  unfold artinSchreierIterated; split_ifs <;> simp [map_sub, map_pow, map_mul, map_X, map_C, substHom_apply]

lemma taylorSubConst_subst_artinSchreierSubst {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hw0 : ∀ m, constantCoeff (w m) = 0) (a : Fin j) (π : P) (b : Fin j) :
    taylorSubConst (fun b => subst w (FiberSystems.artinSchreierSubst p a π b : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) b = subst (taylorSubConst w) (artinSchreierIterated p a π b) := by
  have hD := hasSubst_of_constantCoeff_zero (constantCoeff_taylorSubConst w)
  show taylor (subst w (FiberSystems.artinSchreierSubst p a π b : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) - C (subst w (FiberSystems.artinSchreierSubst p a π b : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) = _
  rw [taylor_subst hw0, taylor_artinSchreierSubst, map_add, map_C, substHom_apply, map_substHom_artinSchreierIterated, subst_add hD, subst_C]
  ring

end

end Desingularization.LogResolution.DeckTransformations.ArtinSchreierIteration
