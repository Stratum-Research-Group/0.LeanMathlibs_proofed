import Desingularization.SemistableReduction.InitialFrames.TaylorSubstitution
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.ArtinSchreierTaylor

section
variable {j : ℕ} {P : Type u} [NormedField P] (O : Subalgebra P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))

def CoeffsMemSubring (F : IteratedPowerSeries j P) : Prop := ∀ I, coeff I F ∈ O

noncomputable def subringValHom : O →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := (O.val : O →ₐ[P] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P).toRingHom

lemma subringValHom_apply (f : O) : subringValHom O f = (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := rfl

open scoped Classical in
noncomputable def liftCoeffs (F : IteratedPowerSeries j P) : MvPowerSeries (Fin j) O :=
  fun I => if h : coeff I F ∈ O then ⟨coeff I F, h⟩ else 0

lemma coeff_liftCoeffs {F : IteratedPowerSeries j P} {I : Fin j →₀ ℕ} (h : coeff I F ∈ O) :
    coeff I (liftCoeffs O F) = ⟨coeff I F, h⟩ := by
  classical
  show (if h : coeff I F ∈ O then (⟨coeff I F, h⟩ : O) else 0) = _
  rw [dif_pos h]

lemma map_subringValHom_liftCoeffs {F : IteratedPowerSeries j P} (h : CoeffsMemSubring O F) : map (subringValHom O) (liftCoeffs O F) = F := by
  ext I : 1
  rw [coeff_map, coeff_liftCoeffs O (h I), subringValHom_apply]

lemma liftCoeffs_map_subringValHom (G : MvPowerSeries (Fin j) O) : liftCoeffs O (map (subringValHom O) G) = G := by
  ext I : 1
  have h : coeff I (map (subringValHom O) G) ∈ O := by rw [coeff_map]; exact (coeff I G).2
  rw [coeff_liftCoeffs O h]
  apply Subtype.ext
  show coeff I (map (subringValHom O) G) = _
  rw [coeff_map, subringValHom_apply]

variable {Q : Type u} [NormedField Q] (ξ : O →+* Q)

noncomputable def mapEvaluation (F : IteratedPowerSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q := map ξ (liftCoeffs O F)

lemma coeff_mapEvaluation {F : IteratedPowerSeries j P} {I : Fin j →₀ ℕ} (h : coeff I F ∈ O) :
    coeff I (mapEvaluation O ξ F) = ξ ⟨coeff I F, h⟩ := by
  rw [mapEvaluation, coeff_map, coeff_liftCoeffs O h]

theorem coeffsMemSubring_subst_and_mapEvaluation_subst {D : Fin j → IteratedPowerSeries j P} (hD0 : ∀ a, constantCoeff (D a) = 0) (hD : ∀ a, CoeffsMemSubring O (D a))
    {G : IteratedPowerSeries j P} (hG : CoeffsMemSubring O G) :
    CoeffsMemSubring O (subst D G) ∧ mapEvaluation O ξ (subst D G) = subst (fun a => mapEvaluation O ξ (D a)) (mapEvaluation O ξ G) := by
  have hDO0 : ∀ a, constantCoeff (liftCoeffs O (D a)) = 0 := fun a => by
    apply Subtype.ext
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_liftCoeffs O (hD a 0)]
    simpa using hD0 a
  have hs := hasSubst_of_constantCoeff_zero hDO0
  have e1 : map (subringValHom O) (subst (fun a => liftCoeffs O (D a)) (liftCoeffs O G)) = subst D G := by
    rw [map_subst hs, map_subringValHom_liftCoeffs O hG]
    congr 1
    funext a
    exact map_subringValHom_liftCoeffs O (hD a)
  have hin : CoeffsMemSubring O (subst D G) := fun I => by
    rw [← e1, coeff_map, subringValHom_apply]; exact (coeff I (subst (fun a => liftCoeffs O (D a)) (liftCoeffs O G))).2
  refine ⟨hin, ?_⟩
  have e2 : liftCoeffs O (subst D G) = subst (fun a => liftCoeffs O (D a)) (liftCoeffs O G) := by
    rw [← e1, liftCoeffs_map_subringValHom]
  rw [mapEvaluation, e2, map_subst hs]
  rfl

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] {p : ℕ} [hp : Fact p.Prime] [CharP P p]

lemma charP_iteratedPowerSeries : CharP (IteratedPowerSeries j P) p :=
  charP_of_injective_ringHom (f := (C : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →+* IteratedPowerSeries j P).comp (C : P →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
    (fun a b h => by simpa using congrArg (fun F => constantCoeff (constantCoeff F)) h) p

variable (p) in
noncomputable def artinSchreierSubstSeries (a : Fin j) (π : P) : Fin j → IteratedPowerSeries j P :=
  fun b => if b = a then X b ^ p - C (C (π ^ (p - 1))) * X b else X b

lemma constantCoeff_artinSchreierSubstSeries (a : Fin j) (π : P) (b : Fin j) : constantCoeff (artinSchreierSubstSeries p a π b) = 0 := by
  unfold artinSchreierSubstSeries; split_ifs <;> simp [hp.out.ne_zero]

lemma constantCoeff_artinSchreierSubst (a : Fin j) (π : P) (b : Fin j) : constantCoeff (UniversalPolydiscs.artinSchreierSubst p a π b : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 0 := by
  unfold UniversalPolydiscs.artinSchreierSubst; split_ifs <;> simp [hp.out.ne_zero]

lemma taylor_artinSchreierSubst (a : Fin j) (π : P) (b : Fin j) :
    taylor (UniversalPolydiscs.artinSchreierSubst p a π b : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = C (UniversalPolydiscs.artinSchreierSubst p a π b : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) + artinSchreierSubstSeries p a π b := by
  have := charP_iteratedPowerSeries (j := j) (P := P) (p := p)
  unfold UniversalPolydiscs.artinSchreierSubst artinSchreierSubstSeries
  split_ifs
  · rw [← taylorHom_apply, map_sub, map_pow, map_mul, taylorHom_apply, taylorHom_apply, taylor_X, taylor_C, add_pow_char,
      map_sub, map_pow, map_mul]
    simp only [map_pow]
    ring
  · rw [taylor_X]

lemma map_substHom_artinSchreierSubstSeries {B : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hB0 : ∀ a, constantCoeff (B a) = 0) (a : Fin j) (π : P) (b : Fin j) :
    map (substHom hB0) (artinSchreierSubstSeries p a π b) = artinSchreierSubstSeries p a π b := by
  unfold artinSchreierSubstSeries; split_ifs <;> simp [map_sub, map_pow, map_mul, map_X, map_C, substHom_apply]

lemma taylorSubConst_subst_artinSchreierSubst_eq_subst {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hw0 : ∀ m, constantCoeff (w m) = 0) (a : Fin j) (π : P) (b : Fin j) :
    taylorSubConst (fun b => subst w (UniversalPolydiscs.artinSchreierSubst p a π b : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) b = subst (taylorSubConst w) (artinSchreierSubstSeries p a π b) := by
  have hD := hasSubst_of_constantCoeff_zero (constantCoeff_taylorSubConst w)
  show taylor (subst w (UniversalPolydiscs.artinSchreierSubst p a π b : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) - C (subst w (UniversalPolydiscs.artinSchreierSubst p a π b : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) = _
  rw [taylor_subst hw0, taylor_artinSchreierSubst, map_add, map_C, substHom_apply, map_substHom_artinSchreierSubstSeries, subst_add hD, subst_C]
  ring

end

end Desingularization.SemistableReduction.AffinoidFrames.ArtinSchreierTaylor
