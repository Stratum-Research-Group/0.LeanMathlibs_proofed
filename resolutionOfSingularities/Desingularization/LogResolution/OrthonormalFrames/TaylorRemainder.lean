import Desingularization.LogResolution.OrthonormalFrames.IteratedArtinSchreier
import Desingularization.LogResolution.IsometricExtensions.SubstitutionOrder
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.DeckTransformations.ArtinSchreierIteration

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma hasIntegralCoeffs_subst {B : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hB0 : ∀ a, constantCoeff (B a) = 0) (hBi : ∀ a, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (B a))
    {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (subst B f) := by
  rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hB0]
  have hadm : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 B := fun a => ⟨hBi a, by rw [hB0, norm_zero]⟩
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasIntegralCoeffs_iff_isCoeffBoundedPow.2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isCoeffBoundedPow_comp hadm le_rfl zero_le_one zero_le_one (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasIntegralCoeffs_iff_isCoeffBoundedPow.1 hf))

lemma hasIntegralCoeffs_hasseDeriv (I : Fin j →₀ ℕ) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (hasseDeriv I f) := fun J => by
  rw [coeff_hasseDeriv, norm_mul, norm_prod]
  refine mul_le_one₀ ?_ (norm_nonneg _) (hf _)
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => IsUltrametricDist.norm_natCast_le_one P _

lemma hasIntegralCoeffs_X (b : Fin j) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (X b : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := fun J => by
  rw [coeff_X]; split_ifs <;> simp

lemma hasIntegralCoeffs_C {c : P} (hc : ‖c‖ ≤ 1) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (C c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := fun J => by
  rw [coeff_C]; split_ifs <;> simp [hc]

lemma hasIntegralCoeffs_artinSchreierSubst {p : ℕ} (a : Fin j) {π : P} (hπ : ‖π‖ < 1) (b : Fin j) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (FiberSystems.artinSchreierSubst p a π b : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
  unfold FiberSystems.artinSchreierSubst
  split_ifs
  · refine (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.integralSeries j P).sub_mem ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.integralSeries j P).pow_mem (hasIntegralCoeffs_X b) p) ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.integralSeries j P).mul_mem (hasIntegralCoeffs_C ?_) (hasIntegralCoeffs_X b))
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hπ.le
  · exact hasIntegralCoeffs_X b

lemma hasBoundedCoeffs_of_hasIntegralCoeffs {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f := ⟨1, hf⟩

lemma supNorm_le_one_of_hasIntegralCoeffs {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) : Desingularization.NonarchimedeanAnalysis.supNorm f ≤ 1 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one hf

lemma hasseDeriv_single_one (b : Fin j) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : hasseDeriv (Finsupp.single b 1) f = Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b f := by
  ext J
  rw [coeff_hasseDeriv, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv, Finset.prod_eq_single b]
  · simp
  · intro s _ hs; simp [Finsupp.single_apply, Ne.symm hs]
  · simp

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] {p : ℕ} [hp : Fact p.Prime] [CharP P p]

variable (p) in
noncomputable def artinSchreierComp (w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (a : Fin j) (π : P) : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P :=
  fun b => subst w (FiberSystems.artinSchreierSubst p a π b : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)

lemma constantCoeff_artinSchreierComp {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hw0 : ∀ m, constantCoeff (w m) = 0) (a : Fin j) (π : P) (b : Fin j) :
    constantCoeff (artinSchreierComp p w a π b) = 0 := by
  rw [artinSchreierComp, FiberSystems.PartialDerivativeLeibniz.constantCoeff_subst_of_constantCoeff_eq_zero hw0]; exact constantCoeff_artinSchreierSubst a π b

noncomputable def taylorRemainderAt {B : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hB0 : ∀ a, constantCoeff (B a) = 0) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : IteratedSeries j P :=
  map (substHom hB0) (taylor f) - C (subst B f)

lemma coeff_taylorRemainderAt {B : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hB0 : ∀ a, constantCoeff (B a) = 0) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (I : Fin j →₀ ℕ) :
    coeff I (taylorRemainderAt hB0 f) = subst B (hasseDeriv I f) - if I = 0 then subst B f else 0 := by
  rw [taylorRemainderAt, map_sub, coeff_map, coeff_taylor, substHom_apply, coeff_C]

lemma constantCoeff_taylorRemainderAt {B : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hB0 : ∀ a, constantCoeff (B a) = 0) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    constantCoeff (taylorRemainderAt hB0 f) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_taylorRemainderAt, hasseDeriv_zero, if_pos rfl, sub_self]

theorem taylorSubConst_subst_subst_artinSchreierSubst {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hw0 : ∀ m, constantCoeff (w m) = 0) (a : Fin j) (π : P)
    (v : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (m : Fin j) :
    taylorSubConst (fun m => subst w (subst (FiberSystems.artinSchreierSubst p a π : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (v m))) m =
      subst (taylorSubConst w) (subst (artinSchreierIterated p a π) (taylorRemainderAt (constantCoeff_artinSchreierComp hw0 a π) (v m))) := by
  have hAS := hasSubst_of_constantCoeff_zero (constantCoeff_artinSchreierSubst (p := p) (j := j) a π)
  have hw := hasSubst_of_constantCoeff_zero hw0
  have hN := hasSubst_of_constantCoeff_zero (constantCoeff_artinSchreierIterated (p := p) (j := j) (P := P) a π)
  have hD := hasSubst_of_constantCoeff_zero (constantCoeff_taylorSubConst w)
  have e0 : subst w (subst (FiberSystems.artinSchreierSubst p a π : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (v m)) = subst (artinSchreierComp p w a π) (v m) :=
    subst_comp_subst_apply hAS hw (v m)
  have e1 : taylorSubConst (artinSchreierComp p w a π) = fun b => subst (taylorSubConst w) (artinSchreierIterated p a π b) := funext (taylorSubConst_subst_artinSchreierSubst hw0 a π)
  show taylor (subst w (subst (FiberSystems.artinSchreierSubst p a π : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (v m))) -
    C (subst w (subst (FiberSystems.artinSchreierSubst p a π : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (v m))) = _
  rw [e0, taylor_subst (constantCoeff_artinSchreierComp hw0 a π), e1, ← subst_comp_subst_apply hN hD, taylorRemainderAt, subst_sub hN, subst_C,
    subst_sub hD, subst_C]

lemma coeff_taylorSubConst (w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (m : Fin j) (I : Fin j →₀ ℕ) :
    coeff I (taylorSubConst w m) = hasseDeriv I (w m) - if I = 0 then w m else 0 := by
  rw [taylorSubConst, map_sub, coeff_taylor, coeff_C]

lemma taylorSubConst_eq_taylorRemainderAt (v : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (m : Fin j) :
    taylorSubConst v m = taylorRemainderAt (B := fun a => (X a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (fun a => by simp) (v m) := by
  ext I : 1
  rw [coeff_taylorSubConst, coeff_taylorRemainderAt, subst_self]; rfl

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] (O : Subalgebra P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
  {p : ℕ} [hp : Fact p.Prime] [CharP P p]

variable (p) in
noncomputable def artinSchreierOverSubring (a : Fin j) (π : P) : Fin j → MvPowerSeries (Fin j) O :=
  fun b => if b = a then X b ^ p - C (algebraMap P O (π ^ (p - 1))) * X b else X b

lemma map_inclusionHom_artinSchreierOverSubring (a : Fin j) (π : P) (b : Fin j) : map (inclusionHom O) (artinSchreierOverSubring O p a π b) = artinSchreierIterated p a π b := by
  unfold artinSchreierOverSubring artinSchreierIterated; split_ifs <;> simp [map_sub, map_pow, map_mul, map_X, map_C, inclusionHom_apply, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C]

lemma coeffsMem_artinSchreierIterated (a : Fin j) (π : P) (b : Fin j) : CoeffsMem O (artinSchreierIterated p a π b) := fun I => by
  rw [← map_inclusionHom_artinSchreierOverSubring O, coeff_map, inclusionHom_apply]; exact (coeff I (artinSchreierOverSubring O p a π b)).2

lemma pushCoeffs_artinSchreierIterated {Q : Type u} [NormedField Q] (ξ : O →+* Q) (a : Fin j) (π : P) (b : Fin j) :
    pushCoeffs O ξ (artinSchreierIterated p a π b) = FiberSystems.artinSchreierSubst p a (ξ (algebraMap P O π)) b := by
  rw [← map_inclusionHom_artinSchreierOverSubring O, pushCoeffs, liftCoeffs_map_inclusionHom]
  unfold artinSchreierOverSubring FiberSystems.artinSchreierSubst; split_ifs <;> simp [map_sub, map_pow, map_mul, map_X, map_C]

lemma coeffsMem_of_hasIntegralCoeffs (hO : ∀ f, f ∈ O ↔ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) {F : IteratedSeries j P} (h : ∀ I, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (coeff I F)) : CoeffsMem O F :=
  fun I => (hO _).2 (hasBoundedCoeffs_of_hasIntegralCoeffs (h I))

end

end Desingularization.LogResolution.DeckTransformations.ArtinSchreierIteration
