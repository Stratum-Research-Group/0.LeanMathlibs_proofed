import Desingularization.SemistableReduction.PthRootSeries.UniversalLeafOnDisc
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.ArtinSchreierLeafTower
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.UniversalPolydiscs Desingularization.SemistableReduction.ArtinSchreierDiscs.PowerVariableSubstitution Desingularization.SemistableReduction.ArtinSchreierDiscs Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {j : ℕ}

lemma powerSeries_subst_X (f : PowerSeries P) : PowerSeries.subst (PowerSeries.X : PowerSeries P) f = f := by
  show MvPowerSeries.subst (fun _ : Unit => (MvPowerSeries.X () : MvPowerSeries Unit P)) f = f
  rw [show (fun _ : Unit => (MvPowerSeries.X () : MvPowerSeries Unit P)) = MvPowerSeries.X from
    funext fun _ => rfl, MvPowerSeries.subst_self]
  rfl

lemma isLeafDisc_X {U : Fin j → PowerSeries P} (hU : ∀ m, CoeffsNormLeOne (U m) ∧ PowerSeries.constantCoeff (U m) = 0) :
    IsLeafDisc (fun m => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) U U PowerSeries.X := by
  refine ⟨hU, coeffsNormLeOne_X (), PowerSeries.constantCoeff_X, ⟨1, by simp⟩, by simp, fun m => ?_, ?_⟩
  · rw [subst_X (fun m => (hU m).2) m, powerSeries_subst_X]
  intro Q _ _ i hi σ _ a f ha hf hf0 h
  refine ⟨f, hf, hf0, ?_, fun m => ?_⟩
  · rw [PowerSeries.map_X, PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero hf0)]
  · have hm := h m
    rwa [map_X, subst_X (fun m => (ha m).2) m] at hm

theorem isUniversalLeafOnDisc_X {U : Fin j → PowerSeries P} (hU : ∀ m, CoeffsNormLeOne (U m) ∧ PowerSeries.constantCoeff (U m) = 0) :
    IsUniversalLeafOnDisc (fun m => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) U U PowerSeries.X := by
  refine ⟨hU, coeffsNormLeOne_X (), PowerSeries.constantCoeff_X, fun S₀ hS => ?_⟩
  have hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (fun l => valueAt S₀ (U l)) := fun l => (taylorSubValue_coeffsNormLeOne_and_norm_valueAt_le hS (hU l).1).2.2.2 (hU l).2
  have e1 : (fun m => mvTaylorSubValue (fun l => valueAt S₀ (U l)) (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) = fun m => X m :=
    funext fun m => (mvTaylorSubValue_X_and_evalAt_X hx m).1
  rw [e1, (taylorSubValue_X_and_valueAt_X hS).1, (taylorSubValue_X_and_valueAt_X hS).2]
  exact isLeafDisc_X fun m => ⟨(taylorSubValue_coeffsNormLeOne_and_norm_valueAt_le hS (hU m).1).1, (taylorSubValue_coeffsNormLeOne_and_norm_valueAt_le hS (hU m).1).2.1⟩

theorem isLeafDisc_of_isUniversalLeafOnDisc {F : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {U u : Fin j → PowerSeries P} {A : PowerSeries P}
    (hF : ∀ m, constantCoeff (F m) = 0) (hU : ∀ m, PowerSeries.constantCoeff (U m) = 0) (h : IsUniversalLeafOnDisc F U u A) :
    IsLeafDisc F U u A := by
  obtain ⟨hu, -, hA0, hG⟩ := h
  have H := hG 0 (by simp)
  have e0 : (fun l => valueAt 0 (u l)) = 0 := funext fun l => by rw [(taylorSubValue_zero_and_valueAt_zero _).2, (hu l).2]; rfl
  have e1 : (fun m => mvTaylorSubValue (fun l => valueAt 0 (u l)) (F m)) = F :=
    funext fun m => by rw [e0, mvTaylorSubValue_zero, hF m, map_zero, sub_zero]
  have e2 : (fun m => taylorSubValue (valueAt 0 A) (U m)) = U :=
    funext fun m => by rw [(taylorSubValue_zero_and_valueAt_zero _).2, hA0, (taylorSubValue_zero_and_valueAt_zero _).1, hU m, map_zero, sub_zero]
  have e3 : (fun m => taylorSubValue 0 (u m)) = u :=
    funext fun m => by rw [(taylorSubValue_zero_and_valueAt_zero _).1, (hu m).2, map_zero, sub_zero]
  have e4 : taylorSubValue 0 A = A := by rw [(taylorSubValue_zero_and_valueAt_zero _).1, hA0, map_zero, sub_zero]
  rw [e1, e2, e3, e4] at H
  exact H

theorem isLeafDisc_subst_of_subst_inverse {F v d : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {U u : Fin j → PowerSeries P} {A : PowerSeries P}
    (hv0 : ∀ m, constantCoeff (v m) = 0) (hvI : ∀ m, CoeffsNormLeOne (v m)) (hd0 : ∀ m, constantCoeff (d m) = 0)
    (hdI : ∀ m, CoeffsNormLeOne (d m)) (hvd : ∀ m, subst v (d m) = X m) (hdv : ∀ m, subst d (v m) = X m)
    (hL : IsLeafDisc F U u A) :
    IsLeafDisc (fun m => subst v (F m)) U (fun m => subst u (d m)) A := by
  obtain ⟨hu, hAI, hA0, hAu, hA1, hAeq, hAuniv⟩ := hL
  have hu0 : ∀ m, constantCoeff (u m) = 0 := fun m => (hu m).2
  have hu2 : ∀ m, constantCoeff (subst u (d m)) = 0 := fun m => constantCoeff_subst_eq_zero hu0 (hd0 m)
  refine ⟨fun m => ⟨coeffsNormLeOne_subst hu0 (fun m => (hu m).1) (hdI m), hu2 m⟩, hAI, hA0, hAu, hA1, fun m => ?_, ?_⟩
  · rw [subst_subst hv0 hu2, ← hAeq m]
    congr 1
    funext n
    rw [← subst_subst hd0 hu0, hdv n, subst_X hu0]
  intro Q _ _ i hi σ _ a f ha hf hf0 hxf
  have ha0 : ∀ m, constantCoeff (a m) = 0 := fun m => (ha m).2
  have hvm0 : ∀ n, constantCoeff (map i (v n)) = 0 := fun n => constantCoeff_map_eq_zero i (hv0 n)
  set a' : Fin j → MvPowerSeries σ Q := fun n => subst a (map i (v n)) with ha'
  have ha'I : ∀ n, CoeffsNormLeOne (a' n) ∧ constantCoeff (a' n) = 0 := fun n =>
    ⟨coeffsNormLeOne_subst ha0 (fun m => (ha m).1) (coeffsNormLeOne_map hi (hvI n)), constantCoeff_subst_eq_zero ha0 (hvm0 n)⟩
  have ha'eq : ∀ m, subst a' (map i (F m)) = PowerSeries.subst f (PowerSeries.map i (U m)) := fun m => by
    rw [← hxf m, map_subst hv0 i, subst_subst hvm0 ha0]
  obtain ⟨θ, hθI, hθ0, hθA, hθu⟩ := hAuniv Q i hi σ a' f ha'I hf hf0 ha'eq
  refine ⟨θ, hθI, hθ0, hθA, fun m => ?_⟩
  have K : subst a' (map i (d m)) = a m := by
    rw [ha', ← subst_subst hvm0 ha0, ← map_subst hv0 i, hvd m, map_X, subst_X ha0]
  have K' : subst a' (map i (d m)) = PowerSeries.subst θ (PowerSeries.map i (subst u (d m))) := by
    rw [show a' = fun s => subst (fun _ : Unit => θ) (map i (u s)) from funext hθu,
      ← subst_subst (fun s => constantCoeff_map_eq_zero i (hu0 s)) (fun _ => hθ0), ← map_subst hu0 i]
    rfl
  rw [← K, K']

lemma taylorExpansionAt_zero (g : PowerSeries P) : taylorExpansionAt 0 g = g := by
  have h1 : taylorExpansionAt 0 g = taylorSubValue 0 g + PowerSeries.C (valueAt 0 g) := by unfold taylorSubValue; ring
  rw [h1, (taylorSubValue_zero_and_valueAt_zero g).1, (taylorSubValue_zero_and_valueAt_zero g).2, sub_add_cancel]

theorem isUniversalLeafOnDisc_subst_artinSchreierLevelMap {p : ℕ} [Fact p.Prime] [CharP P p] {F' v d : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {a : Fin j} {π : P} (hπ : ‖π‖ < 1)
    (hF' : ∀ m, CoeffsNormLeOne (F' m) ∧ constantCoeff (F' m) = 0)
    (hv : ∀ m, CoeffsNormLeOne (v m) ∧ constantCoeff (v m) = 0) (hd : ∀ m, CoeffsNormLeOne (d m) ∧ constantCoeff (d m) = 0)
    (hvd : ∀ m, subst v (d m) = X m) (hdv : ∀ m, subst d (v m) = X m)
    {U u' : Fin j → PowerSeries P} {A' e y : PowerSeries P}
    (hU : ∀ m, CoeffsNormLeOne (U m) ∧ PowerSeries.constantCoeff (U m) = 0) (hG : IsUniversalLeafOnDisc F' U u' A')
    (he0 : PowerSeries.constantCoeff e = 0) (hy0 : PowerSeries.constantCoeff y = 0)
    (hE : ∀ S₀ : P, ‖S₀‖ < 1 → IsUniversalArtinSchreierSolution p π (taylorExpansionAt (PowerSeries.constantCoeff (taylorExpansionAt S₀ e)) (subst u' (d a)))
      (taylorExpansionAt S₀ e - PowerSeries.C (PowerSeries.constantCoeff (taylorExpansionAt S₀ e))) (taylorExpansionAt S₀ y)) :
    IsUniversalLeafOnDisc (fun m => subst (artinSchreierLevelMap p v a π) (F' m)) U
      (fun m => if m = a then y else PowerSeries.subst e (subst u' (d m))) (PowerSeries.subst e A') := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hπ' : ‖π‖ ≤ 1 := hπ.le
  have hv0 : ∀ m, constantCoeff (v m) = 0 := fun m => (hv m).2
  have hvI : ∀ m, CoeffsNormLeOne (v m) := fun m => (hv m).1
  have hd0 : ∀ m, constantCoeff (d m) = 0 := fun m => (hd m).2
  have hdI : ∀ m, CoeffsNormLeOne (d m) := fun m => (hd m).1
  have hL0 : IsLeafDisc F' U u' A' := isLeafDisc_of_isUniversalLeafOnDisc (fun m => (hF' m).2) (fun m => (hU m).2) hG
  obtain ⟨hu', hA'I, hA'0, hGS⟩ := hG
  have hu'0 : ∀ m, PowerSeries.constantCoeff (u' m) = 0 := fun m => (hu' m).2
  have hu'I : ∀ m, CoeffsNormLeOne (u' m) := fun m => (hu' m).1
  have hE0 : IsUniversalArtinSchreierSolution p π (subst u' (d a)) e y := by
    have h0 := hE 0 (by simp)
    simpa only [taylorExpansionAt_zero, he0, map_zero, sub_zero] using h0
  have hO := isLeafDisc_subst_artinSchreierLevelMap hp F' v d a hπ' U u' A' e y hv0 hvI hd0 hdI hdv hvd hL0 hE0 hy0
  obtain ⟨-, heI, -, -, hyI, hyeq, -⟩ := hE0
  set uu : Fin j → PowerSeries P := fun m => if m = a then y else PowerSeries.subst e (subst u' (d m)) with huu
  obtain ⟨huI, hAI, hA0, -⟩ := hO
  refine ⟨huI, hAI, hA0, fun S₀ hS => ?_⟩
  have hu0 : ∀ m, PowerSeries.constantCoeff (uu m) = 0 := fun m => (huI m).2
  have hut0 : ∀ m, constantCoeff (subst u' (d m)) = 0 := fun m => constantCoeff_subst_eq_zero hu'0 (hd0 m)
  have he0' : ∀ _ : Unit, PowerSeries.constantCoeff e = 0 := fun _ => he0
  have K1 : ∀ n, subst uu (artinSchreierSubst p a π n : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = subst (fun _ : Unit => e) (subst u' (d n)) := fun n => by
    rw [subst_artinSchreierSubst hu0]
    split_ifs with h
    · subst h; simp only [huu, if_pos rfl]; exact hyeq
    · simp only [huu, if_neg h]; rfl
  have K2 : ∀ m, subst uu (artinSchreierLevelMap p v a π m) = subst (fun _ : Unit => e) (u' m) := fun m => by
    unfold artinSchreierLevelMap
    rw [subst_subst (constantCoeff_artinSchreierSubst hp a π) hu0, funext K1, ← subst_subst hut0 he0', ← subst_subst hd0 hu'0, hdv m, subst_X hu'0]
  have hT : ‖valueAt S₀ e‖ < 1 := (taylorSubValue_coeffsNormLeOne_and_norm_valueAt_le hS heI).2.2.2 he0
  have hx₀D : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (fun l => valueAt S₀ (uu l)) := fun l => (taylorSubValue_coeffsNormLeOne_and_norm_valueAt_le hS (huI l).1).2.2.2 (huI l).2
  have hx₁D : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (fun l => valueAt (valueAt S₀ e) (u' l)) := fun l => (taylorSubValue_coeffsNormLeOne_and_norm_valueAt_le hT (hu'I l)).2.2.2 (hu'0 l)
  have hASg : ∀ n, CoeffsNormLeOne (artinSchreierSubst p a π n : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ∧ constantCoeff (artinSchreierSubst p a π n : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 0 :=
    fun n => ⟨coeffsNormLeOne_artinSchreierSubst a hπ' n, constantCoeff_artinSchreierSubst hp a π n⟩
  have hzD : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (fun n => Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => valueAt S₀ (uu l)) (artinSchreierSubst p a π n : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) := fun n =>
    (coeffsNormLeOne_mvTaylorSubValue_and_norm_evalAt_le hx₀D (coeffsNormLeOne_artinSchreierSubst a hπ' n)).2.2.2 (constantCoeff_artinSchreierSubst hp a π n)
  have hGG : ∀ n, CoeffsNormLeOne (artinSchreierLevelMap p v a π n) ∧ constantCoeff (artinSchreierLevelMap p v a π n) = 0 :=
    fun n => ⟨coeffsNormLeOne_artinSchreierLevelMap hp hvI a hπ' n, constantCoeff_artinSchreierLevelMap hp hv0 a π n⟩
  have hkey : ∀ n, Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => valueAt S₀ (uu l)) (artinSchreierLevelMap p v a π n) = valueAt (valueAt S₀ e) (u' n) := fun n => by
    rw [← (taylorSubValue_mvSubst_and_valueAt_mvSubst hS huI (hGG n).1).2, K2 n]
    exact (taylorSubValue_powerSeriesSubst_and_valueAt hS heI he0 (hu'I n)).2
  have hzv : ∀ n, Desingularization.NonarchimedeanAnalysis.evalTsum (fun k => Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => valueAt S₀ (uu l)) (artinSchreierSubst p a π k : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (v n) =
      valueAt (valueAt S₀ e) (u' n) := fun n => by
    rw [← hkey n]
    exact ((mvTaylorSubValue_subst_and_evalAt_subst hx₀D hASg (hvI n)).2).symm
  have hx₁d : ∀ n, Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => valueAt (valueAt S₀ e) (u' l)) (d n) =
      Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => valueAt S₀ (uu l)) (artinSchreierSubst p a π n : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := fun n => by
    have h1 := (mvTaylorSubValue_subst_and_evalAt_subst hzD hv (hdI n)).2
    simp only [hvd n, (mvTaylorSubValue_X_and_evalAt_X hzD n).2, hzv] at h1
    exact h1.symm
  have hdv'' : ∀ m, subst (fun n => mvTaylorSubValue (fun l => valueAt (valueAt S₀ e) (u' l)) (d n))
      (mvTaylorSubValue (fun k => Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => valueAt S₀ (uu l)) (artinSchreierSubst p a π k : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (v m)) = X m := fun m => by
    have h1 := (mvTaylorSubValue_subst_and_evalAt_subst hx₁D hd (hvI m)).1
    simp only [hdv m, hx₁d, (mvTaylorSubValue_X_and_evalAt_X hx₁D m).1] at h1
    exact h1.symm
  have hvd'' : ∀ m, subst (fun n => mvTaylorSubValue (fun k => Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => valueAt S₀ (uu l)) (artinSchreierSubst p a π k : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (v n))
      (mvTaylorSubValue (fun l => valueAt (valueAt S₀ e) (u' l)) (d m)) = X m := fun m => by
    have h1 := (mvTaylorSubValue_subst_and_evalAt_subst hzD hv (hdI m)).1
    simp only [hvd m, hzv, (mvTaylorSubValue_X_and_evalAt_X hzD m).1] at h1
    exact h1.symm
  have hE1 : IsUniversalArtinSchreierSolution p π (subst (fun l => taylorSubValue (valueAt S₀ e) (u' l)) (mvTaylorSubValue (fun l => valueAt (valueAt S₀ e) (u' l)) (d a)))
      (taylorSubValue S₀ e) (taylorSubValue S₀ y) := by
    have h3 : IsUniversalArtinSchreierSolution p π (taylorSubValue (valueAt S₀ e) (subst u' (d a))) (taylorSubValue S₀ e) (taylorSubValue S₀ y) := isUniversalArtinSchreierSolution_sub_constantCoeff (hE S₀ hS)
    rwa [(taylorSubValue_mvSubst_and_valueAt_mvSubst hT hu' (hdI a)).1] at h3
  have hO1 := isLeafDisc_subst_artinSchreierLevelMap hp (fun m => mvTaylorSubValue (fun l => valueAt (valueAt S₀ e) (u' l)) (F' m))
    (fun n => mvTaylorSubValue (fun k => Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => valueAt S₀ (uu l)) (artinSchreierSubst p a π k : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (v n))
    (fun n => mvTaylorSubValue (fun l => valueAt (valueAt S₀ e) (u' l)) (d n)) a hπ' (fun m => taylorSubValue (valueAt (valueAt S₀ e) A') (U m))
    (fun m => taylorSubValue (valueAt S₀ e) (u' m)) (taylorSubValue (valueAt S₀ e) A') (taylorSubValue S₀ e) (taylorSubValue S₀ y)
    (fun n => (coeffsNormLeOne_mvTaylorSubValue_and_norm_evalAt_le hzD (hvI n)).2.1) (fun n => (coeffsNormLeOne_mvTaylorSubValue_and_norm_evalAt_le hzD (hvI n)).1)
    (fun n => (coeffsNormLeOne_mvTaylorSubValue_and_norm_evalAt_le hx₁D (hdI n)).2.1) (fun n => (coeffsNormLeOne_mvTaylorSubValue_and_norm_evalAt_le hx₁D (hdI n)).1) hdv'' hvd''
    (hGS (valueAt S₀ e) hT) hE1 (taylorSubValue_coeffsNormLeOne_and_norm_valueAt_le hS hyI).2.1
  have E' : (fun n => mvTaylorSubValue (fun l => valueAt S₀ (uu l)) (artinSchreierLevelMap p v a π n)) =
      artinSchreierLevelMap p (fun n => mvTaylorSubValue (fun k => Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => valueAt S₀ (uu l)) (artinSchreierSubst p a π k : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (v n)) a π :=
    funext fun n => by
      show mvTaylorSubValue (fun l => valueAt S₀ (uu l)) (subst (artinSchreierSubst p a π) (v n)) = subst (artinSchreierSubst p a π) _
      rw [(mvTaylorSubValue_subst_and_evalAt_subst hx₀D hASg (hvI n)).1]
      simp only [mvTaylorSubValue_artinSchreierSubst hx₀D a hπ']
  convert hO1 using 1
  · funext m
    rw [(mvTaylorSubValue_subst_and_evalAt_subst hx₀D hGG (hF' m).1).1, E']
    simp only [hkey]
  · rw [(taylorSubValue_powerSeriesSubst_and_valueAt hS heI he0 hA'I).2]
  · funext m
    by_cases h : m = a
    · simp only [huu, if_pos h]
    · simp only [huu, if_neg h]
      rw [(taylorSubValue_powerSeriesSubst_and_valueAt hS heI he0 (coeffsNormLeOne_subst hu'0 hu'I (hdI m))).1, (taylorSubValue_mvSubst_and_valueAt_mvSubst hT hu' (hdI m)).1]
  · exact (taylorSubValue_powerSeriesSubst_and_valueAt hS heI he0 hA'I).1

end
end Desingularization.SemistableReduction.ArtinSchreierDiscs.ArtinSchreierLeafTower
