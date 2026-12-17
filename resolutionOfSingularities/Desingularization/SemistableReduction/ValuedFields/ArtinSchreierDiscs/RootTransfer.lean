import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.ArtinSchreierShift
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.RestrictionMap
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.DecreasingSeries
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.WittSeriesCorrection
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.HullDynamics Desingularization.SemistableReduction.RegularModels.UniversalSplitting.ExpansionDerivation Desingularization.SemistableReduction.RegularModels.UniversalSplitting Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.UniversalSplitting.ArtinSchreierSolution

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {j : ℕ}

lemma exists_lift_of_root {p : ℕ} [Fact p.Prime] [CharP P p] {v d : Fin j → series j P} {a : Fin j} {π : P} (hπ : ‖π‖ ≤ 1)
    (hv : ∀ m, IntegralityCondition (v m) ∧ constantCoeff (v m) = 0) (hd : ∀ m, IntegralityCondition (d m) ∧ constantCoeff (d m) = 0)
    (hvd : ∀ m, subst v (d m) = X m) (hdv : ∀ m, subst d (v m) = X m) {z : Fin j → P} (hz : IsInDomain z)
    {ζ w : Fin j → PowerSeries P} (hζ0 : ∀ m, PowerSeries.constantCoeff (ζ m) = 0)
    (hw0 : ∀ m, PowerSeries.constantCoeff (w m) = 0) :
    (∀ m, (subst ζ (recenter z (Graph p v a π m)) : PowerSeries P) = w m) ↔
      ∀ n, (subst ζ (artinSchreier p a π n : series j P) : PowerSeries P) =
        subst w (recenter (fun m => Desingularization.SemistableReduction.RegularModels.AdditiveCurves.evalAt z (Graph p v a π m)) (d n)) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hASI : ∀ n, IntegralityCondition (artinSchreier p a π n : series j P) ∧ constantCoeff (artinSchreier p a π n : series j P) = 0 :=
    fun n => ⟨artinSchreier_isIntegral a hπ n, artinSchreier_constantCoeff hp a π n⟩
  set y : Fin j → P := fun n => Desingularization.SemistableReduction.RegularModels.AdditiveCurves.evalAt z (artinSchreier p a π n : series j P) with hy
  have hyD : IsInDomain y := fun n => (recenter_isIntegral hz (hASI n).1).2.2.2 (hASI n).2
  have E0 : ∀ m, recenter z (Graph p v a π m) = subst (artinSchreier p a π : Fin j → series j P) (recenter y (v m)) ∧
      Desingularization.SemistableReduction.RegularModels.AdditiveCurves.evalAt z (Graph p v a π m) = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.evalAt y (v m) := fun m => by
    have h := recenter_subst hz hASI (hv m).1
    rw [show (fun n => recenter z (artinSchreier p a π n : series j P)) = (artinSchreier p a π : Fin j → series j P) from
      funext (residueClass_artinSchreier hz a hπ)] at h
    exact h
  set x : Fin j → P := fun m => Desingularization.SemistableReduction.RegularModels.AdditiveCurves.evalAt z (Graph p v a π m) with hx
  have hxy : x = fun m => Desingularization.SemistableReduction.RegularModels.AdditiveCurves.evalAt y (v m) := funext fun m => (E0 m).2
  have hxD : IsInDomain x := fun m => (recenter_isIntegral hz (generator_isIntegral hp (fun m => (hv m).1) a hπ m)).2.2.2
    (generator_constantCoeff hp (fun m => (hv m).2) a π m)
  have hrv : ∀ m, IntegralityCondition (recenter y (v m)) ∧ constantCoeff (recenter y (v m)) = 0 :=
    fun m => ⟨(recenter_isIntegral hyD (hv m).1).1, (recenter_isIntegral hyD (hv m).1).2.1⟩
  have hrd : ∀ m, IntegralityCondition (recenter x (d m)) ∧ constantCoeff (recenter x (d m)) = 0 :=
    fun m => ⟨(recenter_isIntegral hxD (hd m).1).1, (recenter_isIntegral hxD (hd m).1).2.1⟩
  have I1 : ∀ m, subst (fun n => recenter y (v n)) (recenter x (d m)) = X m ∧ y m = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.evalAt x (d m) := fun m => by
    have h := recenter_subst hyD hv (hd m).1
    rw [hvd m, (recenter_X hyD m).1, (recenter_X hyD m).2, ← hxy] at h
    exact ⟨h.1.symm, h.2⟩
  have I2 : ∀ m, subst (fun n => recenter x (d n)) (recenter y (v m)) = X m := fun m => by
    have h := recenter_subst hxD hd (hv m).1
    rw [hdv m, (recenter_X hxD m).1, show (fun n => Desingularization.SemistableReduction.RegularModels.AdditiveCurves.evalAt x (d n)) = y from funext fun n => (I1 n).2.symm] at h
    exact h.1.symm
  have hAζ : ∀ n, PowerSeries.constantCoeff (subst ζ (artinSchreier p a π n : series j P) : PowerSeries P) = 0 :=
    fun n => constantCoeff_subst hζ0 (hASI n).2
  have K : ∀ m, (subst ζ (recenter z (Graph p v a π m)) : PowerSeries P) =
      subst (fun n => (subst ζ (artinSchreier p a π n : series j P) : PowerSeries P)) (recenter y (v m)) := fun m => by
    rw [(E0 m).1, subst_subst (fun n => (hASI n).2) hζ0]
  constructor
  · intro h n
    rw [← funext h, funext K, ← subst_subst (fun m => (hrv m).2) hAζ, (I1 n).1, subst_X hAζ]
  · intro h m
    rw [K m, funext h, ← subst_subst (fun n => (hrd n).2) hw0, I2 m, subst_X hw0]

lemma mul_mem_of_root (g : P ≃+* P) {σ : Type} (f : MvPowerSeries σ P) :
    map (g.symm : P →+* P) (map (g : P →+* P) f) = f := by
  ext I; simp

lemma transport_of_root {G : Fin j → series j P} (hG : ∀ m, IntegralityCondition (G m) ∧ constantCoeff (G m) = 0)
    {g : P ≃+* P} (hg : iso g) {τl τ1 : Fin j → series j P} (hτl : IsAutomorphism τl) (hτ1 : IsAutomorphism τ1)
    (c1 : ∀ m, comparison τl (G m) = comparison (fun l => map (g : P →+* P) (G l)) (τ1 m))
    {z z' : Fin j → P} (hz : IsInDomain z) (hz' : IsInDomain z')
    (hτz : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.evalAt (fun l => g (z' l)) (τl m) = z m)
    {w0 V : Fin j → PowerSeries P} (hw0 : ∀ m, PowerSeries.constantCoeff (w0 m) = 0)
    (hV0 : ∀ m, PowerSeries.constantCoeff (V m) = 0)
    (hw : ∀ m, (subst w0 (recenter z (G m)) : PowerSeries P) =
      subst (fun l => PowerSeries.map (g : P →+* P) (V l)) (recenter (fun l => g (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.evalAt z' (G l))) (τ1 m))) :
    ∃ F : Fin j → series j P, (∀ m, IntegralityCondition (F m) ∧ constantCoeff (F m) = 0) ∧
      ∀ m, (subst (fun l => PowerSeries.map (g.symm : P →+* P) (subst w0 (F l) : PowerSeries P))
        (recenter z' (G m)) : PowerSeries P) = V m := by
  have hg' : iso (g : P →+* P) := fun x => hg x
  set y' : Fin j → P := fun l => (g : P →+* P) (z' l) with hy'def
  have hy' : IsInDomain y' := fun l => by simp only [y']; rw [hg']; exact hz' l
  have hτz' : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.evalAt y' (τl m) = z m := hτz
  set x₀ : Fin j → P := fun m => Desingularization.SemistableReduction.RegularModels.AdditiveCurves.evalAt z (G m) with hx₀def
  have hx₀ : IsInDomain x₀ := fun m => (recenter_isIntegral hz (hG m).1).2.2.2 (hG m).2
  set gx : Fin j → P := fun l => (g : P →+* P) (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.evalAt z' (G l)) with hgxdef
  have hgx : IsInDomain gx := fun l => by
    simp only [gx]; rw [hg']; exact (recenter_isIntegral hz' (hG l).1).2.2.2 (hG l).2
  have hw' : ∀ m, (subst w0 (recenter z (G m)) : PowerSeries P) =
      subst (fun l => PowerSeries.map (g : P →+* P) (V l)) (recenter gx (τ1 m)) := hw
  have hgG : ∀ l, IntegralityCondition (map (g : P →+* P) (G l)) ∧ constantCoeff (map (g : P →+* P) (G l)) = 0 :=
    fun l => ⟨isIntegral_map hg' (hG l).1, coeff_map _ (hG l).2⟩
  have RM : ∀ l, map (g : P →+* P) (recenter z' (G l)) = recenter y' (map (g : P →+* P) (G l)) ∧
      (g : P →+* P) (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.evalAt z' (G l)) = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.evalAt y' (map (g : P →+* P) (G l)) :=
    fun l => recenter_map hg' hz' (hG l).1
  have hχ0 : ∀ l, constantCoeff (recenter y' (τl l)) = 0 := fun l => (recenter_isIntegral hy' (hτl.1 l).1).2.1
  have E1 : ∀ m, subst (fun l => recenter y' (τl l)) (recenter z (G m)) =
      subst (fun l => map (g : P →+* P) (recenter z' (G l))) (recenter gx (τ1 m)) ∧ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.evalAt gx (τ1 m) = x₀ m := by
    intro m
    have h1 := recenter_comp hy' hτl (hG m).1
    rw [show (fun m => Desingularization.SemistableReduction.RegularModels.AdditiveCurves.evalAt y' (τl m)) = z from funext hτz', c1 m,
      comp_eq_subst (fun l => (hgG l).2)] at h1
    have h2 := recenter_subst hy' hgG (hτ1.1 m).1
    rw [show (fun l => recenter y' (map (g : P →+* P) (G l))) = fun l => map (g : P →+* P) (recenter z' (G l)) from
      funext fun l => (RM l).1.symm,
      show (fun l => Desingularization.SemistableReduction.RegularModels.AdditiveCurves.evalAt y' (map (g : P →+* P) (G l))) = gx from funext fun l => (RM l).2.symm] at h2
    exact ⟨h1.1.symm.trans h2.1, h2.2.symm.trans h1.2⟩
  obtain ⟨σl, hσl, hσl1, hσl2⟩ := isAutomorphism_inv hτl
  have hχb : ∀ l, IntegralityCondition (recenter z (σl l)) ∧ constantCoeff (recenter z (σl l)) = 0 :=
    fun l => ⟨(recenter_isIntegral hz (hσl.1 l).1).1, (recenter_isIntegral hz (hσl.1 l).1).2.1⟩
  have Ev1 : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.evalAt z (σl m) = y' m := fun m => by
    have h := (recenter_comp hy' hτl (hσl.1 m).1).2
    rw [hσl1 m, (recenter_X hy' m).2, show (fun l => Desingularization.SemistableReduction.RegularModels.AdditiveCurves.evalAt y' (τl l)) = z from funext hτz'] at h
    exact h.symm
  have Inv1 : ∀ l, subst (fun m => recenter z (σl m)) (recenter y' (τl l)) = X l := fun l => by
    have h := (recenter_comp hz hσl (hτl.1 l).1).1
    rw [hσl2 l, (recenter_X hz l).1, show (fun m => Desingularization.SemistableReduction.RegularModels.AdditiveCurves.evalAt z (σl m)) = y' from funext Ev1] at h
    exact h.symm
  have hζ0 : ∀ l, PowerSeries.constantCoeff (subst w0 (recenter z (σl l)) : PowerSeries P) = 0 :=
    fun l => constantCoeff_subst hw0 (hχb l).2
  have Z1 : ∀ l, (subst (fun s => (subst w0 (recenter z (σl s)) : PowerSeries P)) (recenter y' (τl l)) : PowerSeries P)
      = w0 l := fun l => by
    rw [← subst_subst (fun s => (hχb s).2) hw0, Inv1 l, subst_X hw0]
  have hgRc0 : ∀ l, constantCoeff (map (g : P →+* P) (recenter z' (G l))) = 0 :=
    fun l => coeff_map _ (recenter_isIntegral hz' (hG l).1).2.1
  have hψ0 : ∀ m, constantCoeff (recenter gx (τ1 m)) = 0 := fun m => (recenter_isIntegral hgx (hτ1.1 m).1).2.1
  have Z2 : ∀ m, (subst w0 (recenter z (G m)) : PowerSeries P) = subst (fun l =>
      (subst (fun s => (subst w0 (recenter z (σl s)) : PowerSeries P)) (map (g : P →+* P) (recenter z' (G l))) :
        PowerSeries P)) (recenter gx (τ1 m)) := fun m => by
    calc (subst w0 (recenter z (G m)) : PowerSeries P) = subst (fun l => (subst (fun s =>
          (subst w0 (recenter z (σl s)) : PowerSeries P)) (recenter y' (τl l)) : PowerSeries P)) (recenter z (G m)) := by
          rw [funext Z1]
      _ = _ := by rw [← subst_subst hχ0 hζ0, (E1 m).1, subst_subst hgRc0 hζ0]
  obtain ⟨σ1, hσ1, hσ11, -⟩ := isAutomorphism_inv hτ1
  have Inv2 : ∀ l, subst (fun m => recenter gx (τ1 m)) (recenter x₀ (σ1 l)) = X l := fun l => by
    have h := (recenter_comp hgx hτ1 (hσ1.1 l).1).1
    rw [hσ11 l, (recenter_X hgx l).1, show (fun m => Desingularization.SemistableReduction.RegularModels.AdditiveCurves.evalAt gx (τ1 m)) = x₀ from funext fun m => (E1 m).2] at h
    exact h.symm
  have hW0 : ∀ l, PowerSeries.constantCoeff (subst (fun s => (subst w0 (recenter z (σl s)) : PowerSeries P))
      (map (g : P →+* P) (recenter z' (G l))) : PowerSeries P) = 0 := fun l => constantCoeff_subst hζ0 (hgRc0 l)
  have hgV0 : ∀ l, PowerSeries.constantCoeff (PowerSeries.map (g : P →+* P) (V l)) = 0 := fun l => by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hV0 l, map_zero]
  have Cancel : ∀ l, (subst (fun s => (subst w0 (recenter z (σl s)) : PowerSeries P))
      (map (g : P →+* P) (recenter z' (G l))) : PowerSeries P) = PowerSeries.map (g : P →+* P) (V l) := by
    intro l
    rw [← subst_X hW0 l, ← Inv2 l, subst_subst hψ0 hW0, funext fun m => ((Z2 m).symm.trans (hw' m)), ← subst_subst hψ0 hgV0,
      Inv2 l, subst_X hgV0]
  refine ⟨fun l => recenter z (σl l), hχb, fun m => ?_⟩
  have h1 : (map (g.symm : P →+* P) (subst (fun s => (subst w0 (recenter z (σl s)) : PowerSeries P))
      (map (g : P →+* P) (recenter z' (G m)))) : PowerSeries P) =
      subst (fun s => map (g.symm : P →+* P) (subst w0 (recenter z (σl s)) : PowerSeries P)) (recenter z' (G m)) := by
    rw [subst_map hζ0, mul_mem_of_root]
  have h3 := congrArg (map (g.symm : P →+* P)) (Cancel m)
  exact h1.symm.trans (h3.trans (mul_mem_of_root g (V m)))

lemma eq_C_add_of_root {f g : PowerSeries P} {r : ℝ} (hf : IsDecreasing f r)
    (h : ∀ n, 0 < n → PowerSeries.coeff n g = PowerSeries.coeff n f) : IsDecreasing g r := by
  unfold IsDecreasing at *
  refine hf.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with n hn
  rw [h n hn]

lemma root_le_bound {f : PowerSeries P} (hf : IntegralityCondition f) (hf0 : PowerSeries.constantCoeff f = 0) {r : ℝ}
    (hr : 0 ≤ r) (hr1 : r ≤ 1) (n : ℕ) : ‖PowerSeries.coeff n f‖ * r ^ n ≤ r := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [hf0, hr]
  · calc ‖PowerSeries.coeff n f‖ * r ^ n ≤ 1 * r ^ n :=
          mul_le_mul_of_nonneg_right (DecayBounds.isIntegral_coeff hf n) (by positivity)
      _ ≤ r := by rw [one_mul]; exact pow_le_of_le_one hr hr1 hn.ne'

lemma exists_root {p : ℕ} [Fact p.Prime] [IsAlgClosed P] (c h : P) : ∃ y : P, y ^ p - c * y = h := by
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

theorem transfer_of_root {p : ℕ} [Fact p.Prime] [CharP P p] [IsAlgClosed P] {v d : Fin j → series j P} {a : Fin j} {π : P}
    (hv : ∀ m, IntegralityCondition (v m) ∧ constantCoeff (v m) = 0) (hd : ∀ m, IntegralityCondition (d m) ∧ constantCoeff (d m) = 0)
    (hvd : ∀ m, subst v (d m) = X m) (hdv : ∀ m, subst d (v m) = X m) (hπ : ‖π‖ < 1) (hπ0 : π ≠ 0)
    {u : Fin j → PowerSeries P} (hu : ∀ m, IntegralityCondition (u m) ∧ PowerSeries.constantCoeff (u m) = 0)
    {g : P ≃+* P} (hg : iso g) {τl τ1 : Fin j → series j P} (hτl : IsAutomorphism τl) (hτ1 : IsAutomorphism τ1)
    (c1 : ∀ m, comparison τl (Graph p v a π m) = comparison (fun l => map (g : P →+* P) (Graph p v a π l)) (τ1 m))
    {T₀ T₀' : P} (h0 : ‖T₀‖ < 1) (h0' : ‖T₀'‖ < 1) {z z' : Fin j → P} (hz : IsInDomain z) (hz' : IsInDomain z')
    (hzx : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.evalAt z (Graph p v a π m) = valuation T₀ (u m)) (hzx' : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.evalAt z' (Graph p v a π m) = valuation T₀' (u m))
    (hτz : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.evalAt (fun l => g (z' l)) (τl m) = z m)
    {θ : PowerSeries P} (hθ : IntegralityCondition θ) (hθ0 : PowerSeries.constantCoeff θ = 0)
    (hθu : ∀ m, PowerSeries.subst θ (rescale T₀ (u m)) =
      subst (fun l => PowerSeries.map (g : P →+* P) (rescale T₀' (u l))) (recenter (fun l => g (valuation T₀' (u l))) (τ1 m)))
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    SplitsOn p π (subst u (d a)) T₀ r → SplitsOn p π (subst u (d a)) T₀' r := by
  rintro ⟨Y, hY, hYd⟩
  have hYd' : IsDecreasing Y r := hYd
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have := charP_mvPolynomial (Q := P) p Unit
  have hπ1 : ‖π‖ ≤ 1 := hπ.le
  have hc : ‖π ^ (p - 1)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hπ (by have := (Fact.out : p.Prime).two_le; omega)
  have hHI : IntegralityCondition (subst u (d a) : PowerSeries P) := sub_mem_ideal (fun m => (hu m).2) (fun m => (hu m).1) (hd a).1
  have hx : IsInDomain (fun m => valuation T₀ (u m)) := fun m => (unitRescale_isIntegral h0 (hu m).1).2.2.2 (hu m).2
  have hru : ∀ m, IntegralityCondition (rescale T₀ (u m)) ∧ PowerSeries.constantCoeff (rescale T₀ (u m)) = 0 :=
    fun m => ⟨(unitRescale_isIntegral h0 (hu m).1).1, (unitRescale_isIntegral h0 (hu m).1).2.1⟩
  have hru' : ∀ m, IntegralityCondition (rescale T₀' (u m)) ∧ PowerSeries.constantCoeff (rescale T₀' (u m)) = 0 :=
    fun m => ⟨(unitRescale_isIntegral h0' (hu m).1).1, (unitRescale_isIntegral h0' (hu m).1).2.1⟩
  have RC := unitRescale_curve h0 hu (hd a).1
  have RC' := unitRescale_curve h0' hu (hd a).1
  have hY0 : PowerSeries.constantCoeff Y ^ p - π ^ (p - 1) * PowerSeries.constantCoeff Y =
      valuation T₀ (subst u (d a) : PowerSeries P) := by
    rw [valuation, ← hY]; simp
  have hη : (Y - PowerSeries.C (PowerSeries.constantCoeff Y)) ^ p -
      PowerSeries.C (π ^ (p - 1)) * (Y - PowerSeries.C (PowerSeries.constantCoeff Y)) =
      rescale T₀ (subst u (d a) : PowerSeries P) := by
    rw [rescale, ← hY, ← hY0, _root_.sub_pow_char]
    simp only [map_sub, map_mul, map_pow]
    ring
  have hηd : IsDecreasing (Y - PowerSeries.C (PowerSeries.constantCoeff Y)) r :=
    eq_C_add_of_root hYd' (fun n hn => by simp [PowerSeries.coeff_C, hn.ne'])
  have hη0 : PowerSeries.constantCoeff (Y - PowerSeries.C (PowerSeries.constantCoeff Y)) = 0 := by simp
  obtain ⟨sη, hsη0, hsη1, hsη⟩ := gaussNorm_artinSchreier hc hr0.le hr1 hηd (unitRescale_isIntegral h0 hHI).1 (unitRescale_isIntegral h0 hHI).2.1 hη
  set η := Y - PowerSeries.C (PowerSeries.constantCoeff Y) with hηdef
  set x : Fin j → P := fun m => valuation T₀ (u m) with hxdef
  have hrdx : ∀ m, IntegralityCondition (recenter x (d m)) ∧ constantCoeff (recenter x (d m)) = 0 :=
    fun m => ⟨(recenter_isIntegral hx (hd m).1).1, (recenter_isIntegral hx (hd m).1).2.1⟩
  set ξ : Fin j → PowerSeries P := fun m => if m = a then η else
    (subst (fun l => rescale T₀ (u l)) (recenter x (d m)) : PowerSeries P) with hξdef
  have hξa : ξ a = η := if_pos rfl
  have hξo : ∀ m, m ≠ a → ξ m = (subst (fun l => rescale T₀ (u l)) (recenter x (d m)) : PowerSeries P) :=
    fun m h => if_neg h
  have hξ0 : ∀ m, PowerSeries.constantCoeff (ξ m) = 0 := fun m => by
    by_cases h : m = a
    · rw [h, hξa]; exact hη0
    · rw [hξo m h]; exact constantCoeff_subst (fun l => (hru l).2) (hrdx m).2
  have hξI : ∀ m, m ≠ a → IntegralityCondition (ξ m) := fun m h => by
    rw [hξo m h]; exact sub_mem_ideal (fun l => (hru l).2) (fun l => (hru l).1) (hrdx m).1
  have L0 : ∀ m, (subst ξ (recenter z (Graph p v a π m)) : PowerSeries P) = rescale T₀ (u m) := by
    refine (exists_lift_of_root hπ1 hv hd hvd hdv hz hξ0 (fun m => (hru m).2)).2 fun n => ?_
    rw [funext hzx, subst_artinSchreier hξ0]
    split_ifs with h
    · rw [h, hξa]; exact hη.trans RC.1
    · exact hξo n h
  set w0 : Fin j → PowerSeries P := fun l => PowerSeries.subst θ (ξ l) with hw0def
  have hw00 : ∀ l, PowerSeries.constantCoeff (w0 l) = 0 := fun l => constantCoeff_subst (fun _ => hθ0) (hξ0 l)
  have hGG : ∀ m, IntegralityCondition (Graph p v a π m) ∧ constantCoeff (Graph p v a π m) = 0 :=
    fun m => ⟨generator_isIntegral hp (fun m => (hv m).1) a hπ1 m, generator_constantCoeff hp (fun m => (hv m).2) a π m⟩
  have hw : ∀ m, (subst w0 (recenter z (Graph p v a π m)) : PowerSeries P) =
      subst (fun l => PowerSeries.map (g : P →+* P) (rescale T₀' (u l)))
        (recenter (fun l => g (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.evalAt z' (Graph p v a π l))) (τ1 m)) := fun m => by
    have e : (fun l => g (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.evalAt z' (Graph p v a π l))) = fun l => g (valuation T₀' (u l)) :=
      funext fun l => by rw [hzx' l]
    rw [e, ← hθu m, ← L0 m]
    exact (subst_subst hξ0 (fun _ => hθ0) _).symm
  obtain ⟨F, hF, hL'⟩ := transport_of_root hGG hg hτl hτ1 c1 hz hz' hτz hw00 (fun m => (hru' m).2) hw
  have hξ'0 : ∀ l, PowerSeries.constantCoeff
      (PowerSeries.map (g.symm : P →+* P) (subst w0 (F l) : PowerSeries P)) = 0 := fun l => by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply,
      show PowerSeries.constantCoeff (subst w0 (F l) : PowerSeries P) = 0 from constantCoeff_subst hw00 (hF l).2, map_zero]
  have hξ'eq : (PowerSeries.map (g.symm : P →+* P) (subst w0 (F a) : PowerSeries P)) ^ p -
      PowerSeries.C (π ^ (p - 1)) * PowerSeries.map (g.symm : P →+* P) (subst w0 (F a) : PowerSeries P) =
      rescale T₀' (subst u (d a) : PowerSeries P) := by
    have L1 := (exists_lift_of_root hπ1 hv hd hvd hdv hz' hξ'0 (fun m => (hru' m).2)).1 hL' a
    rw [funext hzx', subst_artinSchreier hξ'0, if_pos rfl] at L1
    exact L1.trans RC'.1.symm
  have hs0 : 0 < max sη r := lt_max_of_lt_right hr0
  have hs1 : max sη r < 1 := max_lt hsη1 hr1
  have hwd : ∀ m, IsDecreasing (w0 m) r ∧ ∀ n, ‖PowerSeries.coeff n (w0 m)‖ * r ^ n ≤ max sη r := fun m => by
    by_cases h : m = a
    · have H1 := isDecreasing_powerSeries_subst hr0.le hr1 hθ hθ0 hηd hsη0.le
      have e : w0 m = PowerSeries.subst θ η := by rw [hw0def]; simp only []; rw [h, hξa]
      rw [e]
      exact ⟨H1.1, fun n => (H1.2 hsη n).trans (le_max_left _ _)⟩
    · have H1 := isDecreasing_powerSeries_subst hr0.le hr1 hθ hθ0 (isDecreasing_of_integralityCondition (hξI m h) hr0.le hr1) hr0.le
      exact ⟨H1.1, fun n => (H1.2 (root_le_bound (hξI m h) (hξ0 m) hr0.le hr1.le) n).trans (le_max_right _ _)⟩
  have hdec := (isDecreasing_subst_of_constantCoeff_eq_zero hr0.le hs0 hs1 hw00 (fun m => (hwd m).1) (fun m n => (hwd m).2 n)
    (hF a).1 (hF a).2).1
  have hgs : iso (g.symm : P →+* P) := fun y => by
    rw [← hg ((g.symm : P →+* P) y)]; simp
  have hξ'd := isDecreasing_map_of_iso hgs hdec
  obtain ⟨y₀, hy₀⟩ := exists_root (p := p) (π ^ (p - 1)) (valuation T₀' (subst u (d a) : PowerSeries P))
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
    rw [e, hξ'eq, hy₀, rescale, sub_add_cancel]
  · exact eq_C_add_of_root hξ'd (fun n hn => by simp [PowerSeries.coeff_C, hn.ne'])

end
end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.WittSeriesCorrection
