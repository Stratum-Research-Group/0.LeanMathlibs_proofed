import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.ArtinSchreierShift
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.WittSeriesCorrection
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.HullDynamics Desingularization.SemistableReduction.RegularModels.UniversalSplitting.ExpansionDerivation Desingularization.SemistableReduction.RegularModels.UniversalSplitting Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {j : ℕ}

lemma subst_X_eq_leaf (f : PowerSeries P) : PowerSeries.subst (PowerSeries.X : PowerSeries P) f = f := by
  show MvPowerSeries.subst (fun _ : Unit => (MvPowerSeries.X () : MvPowerSeries Unit P)) f = f
  rw [show (fun _ : Unit => (MvPowerSeries.X () : MvPowerSeries Unit P)) = MvPowerSeries.X from
    funext fun _ => rfl, MvPowerSeries.subst_self]
  rfl

lemma subst_leaf_eq_self {U : Fin j → PowerSeries P} (hU : ∀ m, IntegralityCondition (U m) ∧ PowerSeries.constantCoeff (U m) = 0) :
    IsLeaf (fun m => (X m : series j P)) U U PowerSeries.X := by
  refine ⟨hU, isIntegral_X (), PowerSeries.constantCoeff_X, ⟨1, by simp⟩, by simp, fun m => ?_, ?_⟩
  · rw [subst_X (fun m => (hU m).2) m, subst_X_eq_leaf]
  intro Q _ _ i hi σ _ a f ha hf hf0 h
  refine ⟨f, hf, hf0, ?_, fun m => ?_⟩
  · rw [PowerSeries.map_X, PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero hf0)]
  · have hm := h m
    rwa [map_X, subst_X (fun m => (ha m).2) m] at hm

theorem isAdmissible_X {U : Fin j → PowerSeries P} (hU : ∀ m, IntegralityCondition (U m) ∧ PowerSeries.constantCoeff (U m) = 0) :
    IsAdmissible (fun m => (X m : series j P)) U U PowerSeries.X := by
  refine ⟨hU, isIntegral_X (), PowerSeries.constantCoeff_X, fun S₀ hS => ?_⟩
  have hx : IsInDomain (fun l => valuation S₀ (U l)) := fun l => (unitRescale_isIntegral hS (hU l).1).2.2.2 (hU l).2
  have e1 : (fun m => recenter (fun l => valuation S₀ (U l)) (X m : series j P)) = fun m => X m :=
    funext fun m => (recenter_X hx m).1
  rw [e1, (unitRescale_X hS).1, (unitRescale_X hS).2]
  exact subst_leaf_eq_self fun m => ⟨(unitRescale_isIntegral hS (hU m).1).1, (unitRescale_isIntegral hS (hU m).1).2.1⟩

theorem isLeaf_of_isAdmissible {F : Fin j → series j P} {U u : Fin j → PowerSeries P} {A : PowerSeries P}
    (hF : ∀ m, constantCoeff (F m) = 0) (hU : ∀ m, PowerSeries.constantCoeff (U m) = 0) (h : IsAdmissible F U u A) :
    IsLeaf F U u A := by
  obtain ⟨hu, -, hA0, hG⟩ := h
  have H := hG 0 (by simp)
  have e0 : (fun l => valuation 0 (u l)) = 0 := funext fun l => by rw [(unitRescale_zero _).2, (hu l).2]; rfl
  have e1 : (fun m => recenter (fun l => valuation 0 (u l)) (F m)) = F :=
    funext fun m => by rw [e0, recenter_zero, hF m, map_zero, sub_zero]
  have e2 : (fun m => rescale (valuation 0 A) (U m)) = U :=
    funext fun m => by rw [(unitRescale_zero _).2, hA0, (unitRescale_zero _).1, hU m, map_zero, sub_zero]
  have e3 : (fun m => rescale 0 (u m)) = u :=
    funext fun m => by rw [(unitRescale_zero _).1, (hu m).2, map_zero, sub_zero]
  have e4 : rescale 0 A = A := by rw [(unitRescale_zero _).1, hA0, map_zero, sub_zero]
  rw [e1, e2, e3, e4] at H
  exact H

theorem exists_leaf_automorphism {F v d : Fin j → series j P} {U u : Fin j → PowerSeries P} {A : PowerSeries P}
    (hv0 : ∀ m, constantCoeff (v m) = 0) (hvI : ∀ m, IntegralityCondition (v m)) (hd0 : ∀ m, constantCoeff (d m) = 0)
    (hdI : ∀ m, IntegralityCondition (d m)) (hvd : ∀ m, subst v (d m) = X m) (hdv : ∀ m, subst d (v m) = X m)
    (hL : IsLeaf F U u A) :
    IsLeaf (fun m => subst v (F m)) U (fun m => subst u (d m)) A := by
  obtain ⟨hu, hAI, hA0, hAu, hA1, hAeq, hAuniv⟩ := hL
  have hu0 : ∀ m, constantCoeff (u m) = 0 := fun m => (hu m).2
  have hu2 : ∀ m, constantCoeff (subst u (d m)) = 0 := fun m => constantCoeff_subst hu0 (hd0 m)
  refine ⟨fun m => ⟨sub_mem_ideal hu0 (fun m => (hu m).1) (hdI m), hu2 m⟩, hAI, hA0, hAu, hA1, fun m => ?_, ?_⟩
  · rw [subst_subst hv0 hu2, ← hAeq m]
    congr 1
    funext n
    rw [← subst_subst hd0 hu0, hdv n, subst_X hu0]
  intro Q _ _ i hi σ _ a f ha hf hf0 hxf
  have ha0 : ∀ m, constantCoeff (a m) = 0 := fun m => (ha m).2
  have hvm0 : ∀ n, constantCoeff (map i (v n)) = 0 := fun n => coeff_map i (hv0 n)
  set a' : Fin j → MvPowerSeries σ Q := fun n => subst a (map i (v n)) with ha'
  have ha'I : ∀ n, IntegralityCondition (a' n) ∧ constantCoeff (a' n) = 0 := fun n =>
    ⟨sub_mem_ideal ha0 (fun m => (ha m).1) (isIntegral_map hi (hvI n)), constantCoeff_subst ha0 (hvm0 n)⟩
  have ha'eq : ∀ m, subst a' (map i (F m)) = PowerSeries.subst f (PowerSeries.map i (U m)) := fun m => by
    rw [← hxf m, subst_map hv0 i, subst_subst hvm0 ha0]
  obtain ⟨θ, hθI, hθ0, hθA, hθu⟩ := hAuniv Q i hi σ a' f ha'I hf hf0 ha'eq
  refine ⟨θ, hθI, hθ0, hθA, fun m => ?_⟩
  have K : subst a' (map i (d m)) = a m := by
    rw [ha', ← subst_subst hvm0 ha0, ← subst_map hv0 i, hvd m, map_X, subst_X ha0]
  have K' : subst a' (map i (d m)) = PowerSeries.subst θ (PowerSeries.map i (subst u (d m))) := by
    rw [show a' = fun s => subst (fun _ : Unit => θ) (map i (u s)) from funext hθu,
      ← subst_subst (fun s => coeff_map i (hu0 s)) (fun _ => hθ0), ← subst_map hu0 i]
    rfl
  rw [← K, K']

lemma subst_recursion_zero (g : PowerSeries P) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.recenter 0 g = g := by
  have h1 : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.recenter 0 g = rescale 0 g + PowerSeries.C (valuation 0 g) := by unfold rescale; ring
  rw [h1, (unitRescale_zero g).1, (unitRescale_zero g).2, sub_add_cancel]

theorem inductive_step {p : ℕ} [Fact p.Prime] [CharP P p] {F' v d : Fin j → series j P} {a : Fin j} {π : P} (hπ : ‖π‖ < 1)
    (hF' : ∀ m, IntegralityCondition (F' m) ∧ constantCoeff (F' m) = 0)
    (hv : ∀ m, IntegralityCondition (v m) ∧ constantCoeff (v m) = 0) (hd : ∀ m, IntegralityCondition (d m) ∧ constantCoeff (d m) = 0)
    (hvd : ∀ m, subst v (d m) = X m) (hdv : ∀ m, subst d (v m) = X m)
    {U u' : Fin j → PowerSeries P} {A' e y : PowerSeries P}
    (hU : ∀ m, IntegralityCondition (U m) ∧ PowerSeries.constantCoeff (U m) = 0) (hG : IsAdmissible F' U u' A')
    (he0 : PowerSeries.constantCoeff e = 0) (hy0 : PowerSeries.constantCoeff y = 0)
    (hE : ∀ S₀ : P, ‖S₀‖ < 1 → IsUniversallySplit p π (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.recenter (PowerSeries.constantCoeff (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.recenter S₀ e)) (subst u' (d a)))
      (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.recenter S₀ e - PowerSeries.C (PowerSeries.constantCoeff (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.recenter S₀ e))) (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.recenter S₀ y)) :
    IsAdmissible (fun m => subst (Graph p v a π) (F' m)) U
      (fun m => if m = a then y else PowerSeries.subst e (subst u' (d m))) (PowerSeries.subst e A') := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hπ' : ‖π‖ ≤ 1 := hπ.le
  have hv0 : ∀ m, constantCoeff (v m) = 0 := fun m => (hv m).2
  have hvI : ∀ m, IntegralityCondition (v m) := fun m => (hv m).1
  have hd0 : ∀ m, constantCoeff (d m) = 0 := fun m => (hd m).2
  have hdI : ∀ m, IntegralityCondition (d m) := fun m => (hd m).1
  have hL0 : IsLeaf F' U u' A' := isLeaf_of_isAdmissible (fun m => (hF' m).2) (fun m => (hU m).2) hG
  obtain ⟨hu', hA'I, hA'0, hGS⟩ := hG
  have hu'0 : ∀ m, PowerSeries.constantCoeff (u' m) = 0 := fun m => (hu' m).2
  have hu'I : ∀ m, IntegralityCondition (u' m) := fun m => (hu' m).1
  have hE0 : IsUniversallySplit p π (subst u' (d a)) e y := by
    have h00 := hE 0 (by simp)
    simpa only [subst_recursion_zero, he0, map_zero, sub_zero] using h00
  have hO := order_succ_le hp F' v d a hπ' U u' A' e y hv0 hvI hd0 hdI hdv hvd hL0 hE0 hy0
  obtain ⟨-, heI, -, -, hyI, hyeq, -⟩ := hE0
  set uu : Fin j → PowerSeries P := fun m => if m = a then y else PowerSeries.subst e (subst u' (d m)) with huu
  obtain ⟨huI, hAI, hA0, -⟩ := hO
  refine ⟨huI, hAI, hA0, fun S₀ hS => ?_⟩
  have hu0 : ∀ m, PowerSeries.constantCoeff (uu m) = 0 := fun m => (huI m).2
  have hut0 : ∀ m, constantCoeff (subst u' (d m)) = 0 := fun m => constantCoeff_subst hu'0 (hd0 m)
  have he0' : ∀ _ : Unit, PowerSeries.constantCoeff e = 0 := fun _ => he0
  have K1 : ∀ n, subst uu (artinSchreier p a π n : series j P) = subst (fun _ : Unit => e) (subst u' (d n)) := fun n => by
    rw [subst_artinSchreier hu0]
    split_ifs with h
    · subst h; simp only [huu, if_pos rfl]; exact hyeq
    · simp only [huu, if_neg h]; rfl
  have K2 : ∀ m, subst uu (Graph p v a π m) = subst (fun _ : Unit => e) (u' m) := fun m => by
    unfold Graph
    rw [subst_subst (artinSchreier_constantCoeff hp a π) hu0, funext K1, ← subst_subst hut0 he0', ← subst_subst hd0 hu'0, hdv m, subst_X hu'0]
  have hT : ‖valuation S₀ e‖ < 1 := (unitRescale_isIntegral hS heI).2.2.2 he0
  have hx₀D : IsInDomain (fun l => valuation S₀ (uu l)) := fun l => (unitRescale_isIntegral hS (huI l).1).2.2.2 (huI l).2
  have hx₁D : IsInDomain (fun l => valuation (valuation S₀ e) (u' l)) := fun l => (unitRescale_isIntegral hT (hu'I l)).2.2.2 (hu'0 l)
  have hASg : ∀ n, IntegralityCondition (artinSchreier p a π n : series j P) ∧ constantCoeff (artinSchreier p a π n : series j P) = 0 :=
    fun n => ⟨artinSchreier_isIntegral a hπ' n, artinSchreier_constantCoeff hp a π n⟩
  have hzD : IsInDomain (fun n => evalAt (fun l => valuation S₀ (uu l)) (artinSchreier p a π n : series j P)) := fun n =>
    (recenter_isIntegral hx₀D (artinSchreier_isIntegral a hπ' n)).2.2.2 (artinSchreier_constantCoeff hp a π n)
  have hGG : ∀ n, IntegralityCondition (Graph p v a π n) ∧ constantCoeff (Graph p v a π n) = 0 :=
    fun n => ⟨generator_isIntegral hp hvI a hπ' n, generator_constantCoeff hp hv0 a π n⟩
  have hkey : ∀ n, evalAt (fun l => valuation S₀ (uu l)) (Graph p v a π n) = valuation (valuation S₀ e) (u' n) := fun n => by
    rw [← (unitRescale_curve hS huI (hGG n).1).2, K2 n]
    exact (unitRescale_subst hS heI he0 (hu'I n)).2
  have hzv : ∀ n, evalAt (fun k => evalAt (fun l => valuation S₀ (uu l)) (artinSchreier p a π k : series j P)) (v n) =
      valuation (valuation S₀ e) (u' n) := fun n => by
    rw [← hkey n]
    exact ((recenter_subst hx₀D hASg (hvI n)).2).symm
  have hx₁d : ∀ n, evalAt (fun l => valuation (valuation S₀ e) (u' l)) (d n) =
      evalAt (fun l => valuation S₀ (uu l)) (artinSchreier p a π n : series j P) := fun n => by
    have hh := (recenter_subst hzD hv (hdI n)).2
    simp only [hvd n, (recenter_X hzD n).2, hzv] at hh
    exact hh.symm
  have hdv'' : ∀ m, subst (fun n => recenter (fun l => valuation (valuation S₀ e) (u' l)) (d n))
      (recenter (fun k => evalAt (fun l => valuation S₀ (uu l)) (artinSchreier p a π k : series j P)) (v m)) = X m := fun m => by
    have hh := (recenter_subst hx₁D hd (hvI m)).1
    simp only [hdv m, hx₁d, (recenter_X hx₁D m).1] at hh
    exact hh.symm
  have hvd'' : ∀ m, subst (fun n => recenter (fun k => evalAt (fun l => valuation S₀ (uu l)) (artinSchreier p a π k : series j P)) (v n))
      (recenter (fun l => valuation (valuation S₀ e) (u' l)) (d m)) = X m := fun m => by
    have hh := (recenter_subst hzD hv (hdI m)).1
    simp only [hvd m, hzv, (recenter_X hzD m).1] at hh
    exact hh.symm
  have hE1 : IsUniversallySplit p π (subst (fun l => rescale (valuation S₀ e) (u' l)) (recenter (fun l => valuation (valuation S₀ e) (u' l)) (d a)))
      (rescale S₀ e) (rescale S₀ y) := by
    have h3 : IsUniversallySplit p π (rescale (valuation S₀ e) (subst u' (d a))) (rescale S₀ e) (rescale S₀ y) := artinSchreier_shift (hE S₀ hS)
    rwa [(unitRescale_curve hT hu' (hdI a)).1] at h3
  have hO1 := order_succ_le hp (fun m => recenter (fun l => valuation (valuation S₀ e) (u' l)) (F' m))
    (fun n => recenter (fun k => evalAt (fun l => valuation S₀ (uu l)) (artinSchreier p a π k : series j P)) (v n))
    (fun n => recenter (fun l => valuation (valuation S₀ e) (u' l)) (d n)) a hπ' (fun m => rescale (valuation (valuation S₀ e) A') (U m))
    (fun m => rescale (valuation S₀ e) (u' m)) (rescale (valuation S₀ e) A') (rescale S₀ e) (rescale S₀ y)
    (fun n => (recenter_isIntegral hzD (hvI n)).2.1) (fun n => (recenter_isIntegral hzD (hvI n)).1)
    (fun n => (recenter_isIntegral hx₁D (hdI n)).2.1) (fun n => (recenter_isIntegral hx₁D (hdI n)).1) hdv'' hvd''
    (hGS (valuation S₀ e) hT) hE1 (unitRescale_isIntegral hS hyI).2.1
  have E' : (fun n => recenter (fun l => valuation S₀ (uu l)) (Graph p v a π n)) =
      Graph p (fun n => recenter (fun k => evalAt (fun l => valuation S₀ (uu l)) (artinSchreier p a π k : series j P)) (v n)) a π :=
    funext fun n => by
      show recenter (fun l => valuation S₀ (uu l)) (subst (artinSchreier p a π) (v n)) = subst (artinSchreier p a π) _
      rw [(recenter_subst hx₀D hASg (hvI n)).1]
      simp only [residueClass_artinSchreier hx₀D a hπ']
  convert hO1 using 1
  · funext m
    rw [(recenter_subst hx₀D hGG (hF' m).1).1, E']
    simp only [hkey]
  · rw [(unitRescale_subst hS heI he0 hA'I).2]
  · funext m
    by_cases h : m = a
    · simp only [huu, if_pos h]
    · simp only [huu, if_neg h]
      rw [(unitRescale_subst hS heI he0 (sub_mem_ideal hu'0 hu'I (hdI m))).1, (unitRescale_curve hT hu' (hdI m)).1]
  · exact (unitRescale_subst hS heI he0 hA'I).1

end
end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.WittSeriesCorrection
