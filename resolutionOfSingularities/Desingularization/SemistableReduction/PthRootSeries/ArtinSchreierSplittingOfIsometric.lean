import Desingularization.SemistableReduction.PthRootSeries.UniversalLeafOnDisc
import Desingularization.SemistableReduction.PthRootSeries.MapByIsometricEmbedding
import Desingularization.SemistableReduction.PthRootSeries.CoeffTendstoZeroOfSubst
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.ArtinSchreierLeafTower
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.UniversalPolydiscs Desingularization.SemistableReduction.ArtinSchreierDiscs.PowerVariableSubstitution Desingularization.SemistableReduction.ArtinSchreierDiscs Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.ArtinSchreierDiscs.ArtinSchreierOnDisc

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {j : ℕ}

lemma subst_mvTaylorSubValue_eq_iff_artinSchreierSubst {p : ℕ} [Fact p.Prime] [CharP P p] {v d : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {a : Fin j} {π : P} (hπ : ‖π‖ ≤ 1)
    (hv : ∀ m, CoeffsNormLeOne (v m) ∧ constantCoeff (v m) = 0) (hd : ∀ m, CoeffsNormLeOne (d m) ∧ constantCoeff (d m) = 0)
    (hvd : ∀ m, subst v (d m) = X m) (hdv : ∀ m, subst d (v m) = X m) {z : Fin j → P} (hz : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z)
    {ζ w : Fin j → PowerSeries P} (hζ0 : ∀ m, PowerSeries.constantCoeff (ζ m) = 0)
    (hw0 : ∀ m, PowerSeries.constantCoeff (w m) = 0) :
    (∀ m, (subst ζ (mvTaylorSubValue z (artinSchreierLevelMap p v a π m)) : PowerSeries P) = w m) ↔
      ∀ n, (subst ζ (artinSchreierSubst p a π n : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : PowerSeries P) =
        subst w (mvTaylorSubValue (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum z (artinSchreierLevelMap p v a π m)) (d n)) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hASI : ∀ n, CoeffsNormLeOne (artinSchreierSubst p a π n : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ∧ constantCoeff (artinSchreierSubst p a π n : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 0 :=
    fun n => ⟨coeffsNormLeOne_artinSchreierSubst a hπ n, constantCoeff_artinSchreierSubst hp a π n⟩
  set y : Fin j → P := fun n => Desingularization.NonarchimedeanAnalysis.evalTsum z (artinSchreierSubst p a π n : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) with hy
  have hyD : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y := fun n => (coeffsNormLeOne_mvTaylorSubValue_and_norm_evalAt_le hz (hASI n).1).2.2.2 (hASI n).2
  have E0 : ∀ m, mvTaylorSubValue z (artinSchreierLevelMap p v a π m) = subst (artinSchreierSubst p a π : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (mvTaylorSubValue y (v m)) ∧
      Desingularization.NonarchimedeanAnalysis.evalTsum z (artinSchreierLevelMap p v a π m) = Desingularization.NonarchimedeanAnalysis.evalTsum y (v m) := fun m => by
    have h := mvTaylorSubValue_subst_and_evalAt_subst hz hASI (hv m).1
    rw [show (fun n => mvTaylorSubValue z (artinSchreierSubst p a π n : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) = (artinSchreierSubst p a π : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) from
      funext (mvTaylorSubValue_artinSchreierSubst hz a hπ)] at h
    exact h
  set x : Fin j → P := fun m => Desingularization.NonarchimedeanAnalysis.evalTsum z (artinSchreierLevelMap p v a π m) with hx
  have hxy : x = fun m => Desingularization.NonarchimedeanAnalysis.evalTsum y (v m) := funext fun m => (E0 m).2
  have hxD : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x := fun m => (coeffsNormLeOne_mvTaylorSubValue_and_norm_evalAt_le hz (coeffsNormLeOne_artinSchreierLevelMap hp (fun m => (hv m).1) a hπ m)).2.2.2
    (constantCoeff_artinSchreierLevelMap hp (fun m => (hv m).2) a π m)
  have hrv : ∀ m, CoeffsNormLeOne (mvTaylorSubValue y (v m)) ∧ constantCoeff (mvTaylorSubValue y (v m)) = 0 :=
    fun m => ⟨(coeffsNormLeOne_mvTaylorSubValue_and_norm_evalAt_le hyD (hv m).1).1, (coeffsNormLeOne_mvTaylorSubValue_and_norm_evalAt_le hyD (hv m).1).2.1⟩
  have hrd : ∀ m, CoeffsNormLeOne (mvTaylorSubValue x (d m)) ∧ constantCoeff (mvTaylorSubValue x (d m)) = 0 :=
    fun m => ⟨(coeffsNormLeOne_mvTaylorSubValue_and_norm_evalAt_le hxD (hd m).1).1, (coeffsNormLeOne_mvTaylorSubValue_and_norm_evalAt_le hxD (hd m).1).2.1⟩
  have I1 : ∀ m, subst (fun n => mvTaylorSubValue y (v n)) (mvTaylorSubValue x (d m)) = X m ∧ y m = Desingularization.NonarchimedeanAnalysis.evalTsum x (d m) := fun m => by
    have h := mvTaylorSubValue_subst_and_evalAt_subst hyD hv (hd m).1
    rw [hvd m, (mvTaylorSubValue_X_and_evalAt_X hyD m).1, (mvTaylorSubValue_X_and_evalAt_X hyD m).2, ← hxy] at h
    exact ⟨h.1.symm, h.2⟩
  have I2 : ∀ m, subst (fun n => mvTaylorSubValue x (d n)) (mvTaylorSubValue y (v m)) = X m := fun m => by
    have h := mvTaylorSubValue_subst_and_evalAt_subst hxD hd (hv m).1
    rw [hdv m, (mvTaylorSubValue_X_and_evalAt_X hxD m).1, show (fun n => Desingularization.NonarchimedeanAnalysis.evalTsum x (d n)) = y from funext fun n => (I1 n).2.symm] at h
    exact h.1.symm
  have hAζ : ∀ n, PowerSeries.constantCoeff (subst ζ (artinSchreierSubst p a π n : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : PowerSeries P) = 0 :=
    fun n => constantCoeff_subst_eq_zero hζ0 (hASI n).2
  have K : ∀ m, (subst ζ (mvTaylorSubValue z (artinSchreierLevelMap p v a π m)) : PowerSeries P) =
      subst (fun n => (subst ζ (artinSchreierSubst p a π n : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : PowerSeries P)) (mvTaylorSubValue y (v m)) := fun m => by
    rw [(E0 m).1, subst_subst (fun n => (hASI n).2) hζ0]
  constructor
  · intro h n
    rw [← funext h, funext K, ← subst_subst (fun m => (hrv m).2) hAζ, (I1 n).1, subst_X hAζ]
  · intro h m
    rw [K m, funext h, ← subst_subst (fun n => (hrd n).2) hw0, I2 m, subst_X hw0]

lemma mvPowerSeries_map_symm_map (g : P ≃+* P) {σ : Type} (f : MvPowerSeries σ P) :
    map (g.symm : P →+* P) (map (g : P →+* P) f) = f := by
  ext I; simp

lemma exists_subst_symm_mvTaylorSubValue_eq_of_isIsometric {G : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hG : ∀ m, CoeffsNormLeOne (G m) ∧ constantCoeff (G m) = 0)
    {g : P ≃+* P} (hg : IsIsometric g) {τl τ1 : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτl : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τl) (hτ1 : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ1)
    (c1 : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τl (G m) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun l => map (g : P →+* P) (G l)) (τ1 m))
    {z z' : Fin j → P} (hz : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z) (hz' : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z')
    (hτz : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => g (z' l)) (τl m) = z m)
    {w0 V : Fin j → PowerSeries P} (hw0 : ∀ m, PowerSeries.constantCoeff (w0 m) = 0)
    (hV0 : ∀ m, PowerSeries.constantCoeff (V m) = 0)
    (hw : ∀ m, (subst w0 (mvTaylorSubValue z (G m)) : PowerSeries P) =
      subst (fun l => PowerSeries.map (g : P →+* P) (V l)) (mvTaylorSubValue (fun l => g (Desingularization.NonarchimedeanAnalysis.evalTsum z' (G l))) (τ1 m))) :
    ∃ F : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, (∀ m, CoeffsNormLeOne (F m) ∧ constantCoeff (F m) = 0) ∧
      ∀ m, (subst (fun l => PowerSeries.map (g.symm : P →+* P) (subst w0 (F l) : PowerSeries P))
        (mvTaylorSubValue z' (G m)) : PowerSeries P) = V m := by
  have hg' : IsIsometric (g : P →+* P) := fun x => hg x
  set y' : Fin j → P := fun l => (g : P →+* P) (z' l) with hy'def
  have hy' : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y' := fun l => by simp only [y']; rw [hg']; exact hz' l
  have hτz' : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum y' (τl m) = z m := hτz
  set x₀ : Fin j → P := fun m => Desingularization.NonarchimedeanAnalysis.evalTsum z (G m) with hx₀def
  have hx₀ : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x₀ := fun m => (coeffsNormLeOne_mvTaylorSubValue_and_norm_evalAt_le hz (hG m).1).2.2.2 (hG m).2
  set gx : Fin j → P := fun l => (g : P →+* P) (Desingularization.NonarchimedeanAnalysis.evalTsum z' (G l)) with hgxdef
  have hgx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc gx := fun l => by
    simp only [gx]; rw [hg']; exact (coeffsNormLeOne_mvTaylorSubValue_and_norm_evalAt_le hz' (hG l).1).2.2.2 (hG l).2
  have hw' : ∀ m, (subst w0 (mvTaylorSubValue z (G m)) : PowerSeries P) =
      subst (fun l => PowerSeries.map (g : P →+* P) (V l)) (mvTaylorSubValue gx (τ1 m)) := hw
  have hgG : ∀ l, CoeffsNormLeOne (map (g : P →+* P) (G l)) ∧ constantCoeff (map (g : P →+* P) (G l)) = 0 :=
    fun l => ⟨coeffsNormLeOne_map hg' (hG l).1, constantCoeff_map_eq_zero _ (hG l).2⟩
  have RM : ∀ l, map (g : P →+* P) (mvTaylorSubValue z' (G l)) = mvTaylorSubValue y' (map (g : P →+* P) (G l)) ∧
      (g : P →+* P) (Desingularization.NonarchimedeanAnalysis.evalTsum z' (G l)) = Desingularization.NonarchimedeanAnalysis.evalTsum y' (map (g : P →+* P) (G l)) :=
    fun l => map_mvTaylorSubValue_and_evalAt hg' hz' (hG l).1
  have hχ0 : ∀ l, constantCoeff (mvTaylorSubValue y' (τl l)) = 0 := fun l => (coeffsNormLeOne_mvTaylorSubValue_and_norm_evalAt_le hy' (hτl.1 l).1).2.1
  have E1 : ∀ m, subst (fun l => mvTaylorSubValue y' (τl l)) (mvTaylorSubValue z (G m)) =
      subst (fun l => map (g : P →+* P) (mvTaylorSubValue z' (G l))) (mvTaylorSubValue gx (τ1 m)) ∧ Desingularization.NonarchimedeanAnalysis.evalTsum gx (τ1 m) = x₀ m := by
    intro m
    have h1 := mvTaylorSubValue_comp_and_evalAt_comp hy' hτl (hG m).1
    rw [show (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum y' (τl m)) = z from funext hτz', c1 m,
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst (fun l => (hgG l).2)] at h1
    have h2 := mvTaylorSubValue_subst_and_evalAt_subst hy' hgG (hτ1.1 m).1
    rw [show (fun l => mvTaylorSubValue y' (map (g : P →+* P) (G l))) = fun l => map (g : P →+* P) (mvTaylorSubValue z' (G l)) from
      funext fun l => (RM l).1.symm,
      show (fun l => Desingularization.NonarchimedeanAnalysis.evalTsum y' (map (g : P →+* P) (G l))) = gx from funext fun l => (RM l).2.symm] at h2
    exact ⟨h1.1.symm.trans h2.1, h2.2.symm.trans h1.2⟩
  obtain ⟨σl, hσl, hσl1, hσl2⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_inverse_of_isPolydiscAutomorphism hτl
  have hχb : ∀ l, CoeffsNormLeOne (mvTaylorSubValue z (σl l)) ∧ constantCoeff (mvTaylorSubValue z (σl l)) = 0 :=
    fun l => ⟨(coeffsNormLeOne_mvTaylorSubValue_and_norm_evalAt_le hz (hσl.1 l).1).1, (coeffsNormLeOne_mvTaylorSubValue_and_norm_evalAt_le hz (hσl.1 l).1).2.1⟩
  have Ev1 : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum z (σl m) = y' m := fun m => by
    have h := (mvTaylorSubValue_comp_and_evalAt_comp hy' hτl (hσl.1 m).1).2
    rw [hσl1 m, (mvTaylorSubValue_X_and_evalAt_X hy' m).2, show (fun l => Desingularization.NonarchimedeanAnalysis.evalTsum y' (τl l)) = z from funext hτz'] at h
    exact h.symm
  have Inv1 : ∀ l, subst (fun m => mvTaylorSubValue z (σl m)) (mvTaylorSubValue y' (τl l)) = X l := fun l => by
    have h := (mvTaylorSubValue_comp_and_evalAt_comp hz hσl (hτl.1 l).1).1
    rw [hσl2 l, (mvTaylorSubValue_X_and_evalAt_X hz l).1, show (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum z (σl m)) = y' from funext Ev1] at h
    exact h.symm
  have hζ0 : ∀ l, PowerSeries.constantCoeff (subst w0 (mvTaylorSubValue z (σl l)) : PowerSeries P) = 0 :=
    fun l => constantCoeff_subst_eq_zero hw0 (hχb l).2
  have Z1 : ∀ l, (subst (fun s => (subst w0 (mvTaylorSubValue z (σl s)) : PowerSeries P)) (mvTaylorSubValue y' (τl l)) : PowerSeries P)
      = w0 l := fun l => by
    rw [← subst_subst (fun s => (hχb s).2) hw0, Inv1 l, subst_X hw0]
  have hgRc0 : ∀ l, constantCoeff (map (g : P →+* P) (mvTaylorSubValue z' (G l))) = 0 :=
    fun l => constantCoeff_map_eq_zero _ (coeffsNormLeOne_mvTaylorSubValue_and_norm_evalAt_le hz' (hG l).1).2.1
  have hψ0 : ∀ m, constantCoeff (mvTaylorSubValue gx (τ1 m)) = 0 := fun m => (coeffsNormLeOne_mvTaylorSubValue_and_norm_evalAt_le hgx (hτ1.1 m).1).2.1
  have Z2 : ∀ m, (subst w0 (mvTaylorSubValue z (G m)) : PowerSeries P) = subst (fun l =>
      (subst (fun s => (subst w0 (mvTaylorSubValue z (σl s)) : PowerSeries P)) (map (g : P →+* P) (mvTaylorSubValue z' (G l))) :
        PowerSeries P)) (mvTaylorSubValue gx (τ1 m)) := fun m => by
    calc (subst w0 (mvTaylorSubValue z (G m)) : PowerSeries P) = subst (fun l => (subst (fun s =>
          (subst w0 (mvTaylorSubValue z (σl s)) : PowerSeries P)) (mvTaylorSubValue y' (τl l)) : PowerSeries P)) (mvTaylorSubValue z (G m)) := by
          rw [funext Z1]
      _ = _ := by rw [← subst_subst hχ0 hζ0, (E1 m).1, subst_subst hgRc0 hζ0]
  obtain ⟨σ1, hσ1, hσ11, -⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_inverse_of_isPolydiscAutomorphism hτ1
  have Inv2 : ∀ l, subst (fun m => mvTaylorSubValue gx (τ1 m)) (mvTaylorSubValue x₀ (σ1 l)) = X l := fun l => by
    have h := (mvTaylorSubValue_comp_and_evalAt_comp hgx hτ1 (hσ1.1 l).1).1
    rw [hσ11 l, (mvTaylorSubValue_X_and_evalAt_X hgx l).1, show (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum gx (τ1 m)) = x₀ from funext fun m => (E1 m).2] at h
    exact h.symm
  have hW0 : ∀ l, PowerSeries.constantCoeff (subst (fun s => (subst w0 (mvTaylorSubValue z (σl s)) : PowerSeries P))
      (map (g : P →+* P) (mvTaylorSubValue z' (G l))) : PowerSeries P) = 0 := fun l => constantCoeff_subst_eq_zero hζ0 (hgRc0 l)
  have hgV0 : ∀ l, PowerSeries.constantCoeff (PowerSeries.map (g : P →+* P) (V l)) = 0 := fun l => by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hV0 l, map_zero]
  have Cancel : ∀ l, (subst (fun s => (subst w0 (mvTaylorSubValue z (σl s)) : PowerSeries P))
      (map (g : P →+* P) (mvTaylorSubValue z' (G l))) : PowerSeries P) = PowerSeries.map (g : P →+* P) (V l) := by
    intro l
    rw [← subst_X hW0 l, ← Inv2 l, subst_subst hψ0 hW0, funext fun m => ((Z2 m).symm.trans (hw' m)), ← subst_subst hψ0 hgV0,
      Inv2 l, subst_X hgV0]
  refine ⟨fun l => mvTaylorSubValue z (σl l), hχb, fun m => ?_⟩
  have h1 : (map (g.symm : P →+* P) (subst (fun s => (subst w0 (mvTaylorSubValue z (σl s)) : PowerSeries P))
      (map (g : P →+* P) (mvTaylorSubValue z' (G m)))) : PowerSeries P) =
      subst (fun s => map (g.symm : P →+* P) (subst w0 (mvTaylorSubValue z (σl s)) : PowerSeries P)) (mvTaylorSubValue z' (G m)) := by
    rw [map_subst hζ0, mvPowerSeries_map_symm_map]
  have h3 := congrArg (map (g.symm : P →+* P)) (Cancel m)
  exact h1.symm.trans (h3.trans (mvPowerSeries_map_symm_map g (V m)))

lemma coeffTendstoZeroOnClosedDisc_of_coeff_eq_of_pos {f g : PowerSeries P} {r : ℝ} (hf : CoeffTendstoZeroOnClosedDisc f r)
    (h : ∀ n, 0 < n → PowerSeries.coeff n g = PowerSeries.coeff n f) : CoeffTendstoZeroOnClosedDisc g r := by
  unfold CoeffTendstoZeroOnClosedDisc at *
  refine hf.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with n hn
  rw [h n hn]

lemma norm_coeff_mul_pow_le {f : PowerSeries P} (hf : CoeffsNormLeOne f) (hf0 : PowerSeries.constantCoeff f = 0) {r : ℝ}
    (hr : 0 ≤ r) (hr1 : r ≤ 1) (n : ℕ) : ‖PowerSeries.coeff n f‖ * r ^ n ≤ r := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [hf0, hr]
  · calc ‖PowerSeries.coeff n f‖ * r ^ n ≤ 1 * r ^ n :=
          mul_le_mul_of_nonneg_right (GaussBound.norm_coeff_le_one_of_coeffsNormLeOne hf n) (by positivity)
      _ ≤ r := by rw [one_mul]; exact pow_le_of_le_one hr hr1 hn.ne'

lemma exists_pow_char_sub_mul_eq_of_isAlgClosed {p : ℕ} [Fact p.Prime] [IsAlgClosed P] (c h : P) : ∃ y : P, y ^ p - c * y = h := by
  have hp2 := (Fact.out : p.Prime).two_le
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root
    (Polynomial.X ^ p - Polynomial.C c * Polynomial.X - Polynomial.C h) (by
      rw [sub_sub, Polynomial.degree_sub_eq_left_of_degree_lt]
      · rw [Polynomial.degree_X_pow]; exact_mod_cast (by omega : p ≠ 0)
      · rw [Polynomial.degree_X_pow]
        exact lt_of_le_of_lt Polynomial.degree_linear_le (by exact_mod_cast (by omega : 1 < p)))
  refine ⟨y, ?_⟩
  simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_mul, Polynomial.eval_C] at hy
  linear_combination hy

theorem artinSchreierSplitsOn_imp_of_isIsometric {p : ℕ} [Fact p.Prime] [CharP P p] [IsAlgClosed P] {v d : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {a : Fin j} {π : P}
    (hv : ∀ m, CoeffsNormLeOne (v m) ∧ constantCoeff (v m) = 0) (hd : ∀ m, CoeffsNormLeOne (d m) ∧ constantCoeff (d m) = 0)
    (hvd : ∀ m, subst v (d m) = X m) (hdv : ∀ m, subst d (v m) = X m) (hπ : ‖π‖ < 1) (hπ0 : π ≠ 0)
    {u : Fin j → PowerSeries P} (hu : ∀ m, CoeffsNormLeOne (u m) ∧ PowerSeries.constantCoeff (u m) = 0)
    {g : P ≃+* P} (hg : IsIsometric g) {τl τ1 : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτl : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τl) (hτ1 : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ1)
    (c1 : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τl (artinSchreierLevelMap p v a π m) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun l => map (g : P →+* P) (artinSchreierLevelMap p v a π l)) (τ1 m))
    {T₀ T₀' : P} (h0 : ‖T₀‖ < 1) (h0' : ‖T₀'‖ < 1) {z z' : Fin j → P} (hz : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z) (hz' : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z')
    (hzx : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum z (artinSchreierLevelMap p v a π m) = valueAt T₀ (u m)) (hzx' : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum z' (artinSchreierLevelMap p v a π m) = valueAt T₀' (u m))
    (hτz : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => g (z' l)) (τl m) = z m)
    {θ : PowerSeries P} (hθ : CoeffsNormLeOne θ) (hθ0 : PowerSeries.constantCoeff θ = 0)
    (hθu : ∀ m, PowerSeries.subst θ (taylorSubValue T₀ (u m)) =
      subst (fun l => PowerSeries.map (g : P →+* P) (taylorSubValue T₀' (u l))) (mvTaylorSubValue (fun l => g (valueAt T₀' (u l))) (τ1 m)))
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ArtinSchreierSplitsOn p π (subst u (d a)) T₀ r → ArtinSchreierSplitsOn p π (subst u (d a)) T₀' r := by
  rintro ⟨Y, hY, hYd⟩
  have hYd' : CoeffTendstoZeroOnClosedDisc Y r := hYd
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have := charP_mvPowerSeries (Q := P) p Unit
  have hπ1 : ‖π‖ ≤ 1 := hπ.le
  have hc : ‖π ^ (p - 1)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hπ (by have := (Fact.out : p.Prime).two_le; omega)
  have hHI : CoeffsNormLeOne (subst u (d a) : PowerSeries P) := coeffsNormLeOne_subst (fun m => (hu m).2) (fun m => (hu m).1) (hd a).1
  have hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (fun m => valueAt T₀ (u m)) := fun m => (taylorSubValue_coeffsNormLeOne_and_norm_valueAt_le h0 (hu m).1).2.2.2 (hu m).2
  have hru : ∀ m, CoeffsNormLeOne (taylorSubValue T₀ (u m)) ∧ PowerSeries.constantCoeff (taylorSubValue T₀ (u m)) = 0 :=
    fun m => ⟨(taylorSubValue_coeffsNormLeOne_and_norm_valueAt_le h0 (hu m).1).1, (taylorSubValue_coeffsNormLeOne_and_norm_valueAt_le h0 (hu m).1).2.1⟩
  have hru' : ∀ m, CoeffsNormLeOne (taylorSubValue T₀' (u m)) ∧ PowerSeries.constantCoeff (taylorSubValue T₀' (u m)) = 0 :=
    fun m => ⟨(taylorSubValue_coeffsNormLeOne_and_norm_valueAt_le h0' (hu m).1).1, (taylorSubValue_coeffsNormLeOne_and_norm_valueAt_le h0' (hu m).1).2.1⟩
  have RC := taylorSubValue_mvSubst_and_valueAt_mvSubst h0 hu (hd a).1
  have RC' := taylorSubValue_mvSubst_and_valueAt_mvSubst h0' hu (hd a).1
  have hY0 : PowerSeries.constantCoeff Y ^ p - π ^ (p - 1) * PowerSeries.constantCoeff Y =
      valueAt T₀ (subst u (d a) : PowerSeries P) := by
    rw [valueAt, ← hY]; simp
  have hη : (Y - PowerSeries.C (PowerSeries.constantCoeff Y)) ^ p -
      PowerSeries.C (π ^ (p - 1)) * (Y - PowerSeries.C (PowerSeries.constantCoeff Y)) =
      taylorSubValue T₀ (subst u (d a) : PowerSeries P) := by
    rw [taylorSubValue, ← hY, ← hY0, _root_.sub_pow_char]
    simp only [map_sub, map_mul, map_pow]
    ring
  have hηd : CoeffTendstoZeroOnClosedDisc (Y - PowerSeries.C (PowerSeries.constantCoeff Y)) r :=
    coeffTendstoZeroOnClosedDisc_of_coeff_eq_of_pos hYd' (fun n hn => by simp [PowerSeries.coeff_C, hn.ne'])
  have hη0 : PowerSeries.constantCoeff (Y - PowerSeries.C (PowerSeries.constantCoeff Y)) = 0 := by simp
  obtain ⟨sη, hsη0, hsη1, hsη⟩ := exists_norm_coeff_mul_pow_le_lt_one_of_artinSchreier hc hr0.le hr1 hηd (taylorSubValue_coeffsNormLeOne_and_norm_valueAt_le h0 hHI).1 (taylorSubValue_coeffsNormLeOne_and_norm_valueAt_le h0 hHI).2.1 hη
  set η := Y - PowerSeries.C (PowerSeries.constantCoeff Y) with hηdef
  set x : Fin j → P := fun m => valueAt T₀ (u m) with hxdef
  have hrdx : ∀ m, CoeffsNormLeOne (mvTaylorSubValue x (d m)) ∧ constantCoeff (mvTaylorSubValue x (d m)) = 0 :=
    fun m => ⟨(coeffsNormLeOne_mvTaylorSubValue_and_norm_evalAt_le hx (hd m).1).1, (coeffsNormLeOne_mvTaylorSubValue_and_norm_evalAt_le hx (hd m).1).2.1⟩
  set ξ : Fin j → PowerSeries P := fun m => if m = a then η else
    (subst (fun l => taylorSubValue T₀ (u l)) (mvTaylorSubValue x (d m)) : PowerSeries P) with hξdef
  have hξa : ξ a = η := if_pos rfl
  have hξo : ∀ m, m ≠ a → ξ m = (subst (fun l => taylorSubValue T₀ (u l)) (mvTaylorSubValue x (d m)) : PowerSeries P) :=
    fun m h => if_neg h
  have hξ0 : ∀ m, PowerSeries.constantCoeff (ξ m) = 0 := fun m => by
    by_cases h : m = a
    · rw [h, hξa]; exact hη0
    · rw [hξo m h]; exact constantCoeff_subst_eq_zero (fun l => (hru l).2) (hrdx m).2
  have hξI : ∀ m, m ≠ a → CoeffsNormLeOne (ξ m) := fun m h => by
    rw [hξo m h]; exact coeffsNormLeOne_subst (fun l => (hru l).2) (fun l => (hru l).1) (hrdx m).1
  have L0 : ∀ m, (subst ξ (mvTaylorSubValue z (artinSchreierLevelMap p v a π m)) : PowerSeries P) = taylorSubValue T₀ (u m) := by
    refine (subst_mvTaylorSubValue_eq_iff_artinSchreierSubst hπ1 hv hd hvd hdv hz hξ0 (fun m => (hru m).2)).2 fun n => ?_
    rw [funext hzx, subst_artinSchreierSubst hξ0]
    split_ifs with h
    · rw [h, hξa]; exact hη.trans RC.1
    · exact hξo n h
  set w0 : Fin j → PowerSeries P := fun l => PowerSeries.subst θ (ξ l) with hw0def
  have hw00 : ∀ l, PowerSeries.constantCoeff (w0 l) = 0 := fun l => constantCoeff_subst_eq_zero (fun _ => hθ0) (hξ0 l)
  have hGG : ∀ m, CoeffsNormLeOne (artinSchreierLevelMap p v a π m) ∧ constantCoeff (artinSchreierLevelMap p v a π m) = 0 :=
    fun m => ⟨coeffsNormLeOne_artinSchreierLevelMap hp (fun m => (hv m).1) a hπ1 m, constantCoeff_artinSchreierLevelMap hp (fun m => (hv m).2) a π m⟩
  have hw : ∀ m, (subst w0 (mvTaylorSubValue z (artinSchreierLevelMap p v a π m)) : PowerSeries P) =
      subst (fun l => PowerSeries.map (g : P →+* P) (taylorSubValue T₀' (u l)))
        (mvTaylorSubValue (fun l => g (Desingularization.NonarchimedeanAnalysis.evalTsum z' (artinSchreierLevelMap p v a π l))) (τ1 m)) := fun m => by
    have e : (fun l => g (Desingularization.NonarchimedeanAnalysis.evalTsum z' (artinSchreierLevelMap p v a π l))) = fun l => g (valueAt T₀' (u l)) :=
      funext fun l => by rw [hzx' l]
    rw [e, ← hθu m, ← L0 m]
    exact (subst_subst hξ0 (fun _ => hθ0) _).symm
  obtain ⟨F, hF, hL'⟩ := exists_subst_symm_mvTaylorSubValue_eq_of_isIsometric hGG hg hτl hτ1 c1 hz hz' hτz hw00 (fun m => (hru' m).2) hw
  have hξ'0 : ∀ l, PowerSeries.constantCoeff
      (PowerSeries.map (g.symm : P →+* P) (subst w0 (F l) : PowerSeries P)) = 0 := fun l => by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply,
      show PowerSeries.constantCoeff (subst w0 (F l) : PowerSeries P) = 0 from constantCoeff_subst_eq_zero hw00 (hF l).2, map_zero]
  have hξ'eq : (PowerSeries.map (g.symm : P →+* P) (subst w0 (F a) : PowerSeries P)) ^ p -
      PowerSeries.C (π ^ (p - 1)) * PowerSeries.map (g.symm : P →+* P) (subst w0 (F a) : PowerSeries P) =
      taylorSubValue T₀' (subst u (d a) : PowerSeries P) := by
    have L1 := (subst_mvTaylorSubValue_eq_iff_artinSchreierSubst hπ1 hv hd hvd hdv hz' hξ'0 (fun m => (hru' m).2)).1 hL' a
    rw [funext hzx', subst_artinSchreierSubst hξ'0, if_pos rfl] at L1
    exact L1.trans RC'.1.symm
  have hs0 : 0 < max sη r := lt_max_of_lt_right hr0
  have hs1 : max sη r < 1 := max_lt hsη1 hr1
  have hwd : ∀ m, CoeffTendstoZeroOnClosedDisc (w0 m) r ∧ ∀ n, ‖PowerSeries.coeff n (w0 m)‖ * r ^ n ≤ max sη r := fun m => by
    by_cases h : m = a
    · have H1 := coeffTendstoZeroOnClosedDisc_powerSeries_subst hr0.le hr1 hθ hθ0 hηd hsη0.le
      have e : w0 m = PowerSeries.subst θ η := by rw [hw0def]; simp only []; rw [h, hξa]
      rw [e]
      exact ⟨H1.1, fun n => (H1.2 hsη n).trans (le_max_left _ _)⟩
    · have H1 := coeffTendstoZeroOnClosedDisc_powerSeries_subst hr0.le hr1 hθ hθ0 (coeffTendstoZeroOnClosedDisc_of_coeffsNormLeOne (hξI m h) hr0.le hr1) hr0.le
      exact ⟨H1.1, fun n => (H1.2 (norm_coeff_mul_pow_le (hξI m h) (hξ0 m) hr0.le hr1.le) n).trans (le_max_right _ _)⟩
  have hdec := (coeffTendstoZeroOnClosedDisc_subst_of_constantCoeff_eq_zero hr0.le hs0 hs1 hw00 (fun m => (hwd m).1) (fun m n => (hwd m).2 n)
    (hF a).1 (hF a).2).1
  have hgs : IsIsometric (g.symm : P →+* P) := fun y => by
    rw [← hg ((g.symm : P →+* P) y)]; simp
  have hξ'd := coeffTendstoZeroOnClosedDisc_map_of_isIsometric hgs hdec
  obtain ⟨y₀, hy₀⟩ := exists_pow_char_sub_mul_eq_of_isAlgClosed (p := p) (π ^ (p - 1)) (valueAt T₀' (subst u (d a) : PowerSeries P))
  refine ⟨PowerSeries.map (g.symm : P →+* P) (subst w0 (F a) : PowerSeries P) + PowerSeries.C y₀, ?_, ?_⟩
  · have e : (PowerSeries.map (g.symm : P →+* P) (subst w0 (F a) : PowerSeries P) + PowerSeries.C y₀) ^ p -
        PowerSeries.C (π ^ (p - 1)) *
          (PowerSeries.map (g.symm : P →+* P) (subst w0 (F a) : PowerSeries P) + PowerSeries.C y₀) =
        ((PowerSeries.map (g.symm : P →+* P) (subst w0 (F a) : PowerSeries P)) ^ p -
          PowerSeries.C (π ^ (p - 1)) * PowerSeries.map (g.symm : P →+* P) (subst w0 (F a) : PowerSeries P)) +
        PowerSeries.C (y₀ ^ p - π ^ (p - 1) * y₀) := by
      rw [_root_.add_pow_char]
      simp only [map_sub, map_mul, map_pow]
      ring
    rw [e, hξ'eq, hy₀, taylorSubValue, sub_add_cancel]
  · exact coeffTendstoZeroOnClosedDisc_of_coeff_eq_of_pos hξ'd (fun n hn => by simp [PowerSeries.coeff_C, hn.ne'])

end
end Desingularization.SemistableReduction.ArtinSchreierDiscs.ArtinSchreierLeafTower
