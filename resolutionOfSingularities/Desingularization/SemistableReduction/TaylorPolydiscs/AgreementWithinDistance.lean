import Desingularization.SemistableReduction.TaylorPolydiscs.CloseIsometries
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.FiniteFibers
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

variable {k : Type u} [Field k] {p : ℕ}

lemma norm_psi_algebraMap {j : ℕ} {P : Type u} [NormedField P] (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) (x : P) :
    ‖G.ψ (algebraMap P G.O x)‖ = ‖x‖ := by
  rw [G.iso]
  have : ((algebraMap P G.O x : G.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = C x := by
    show algebraMap P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) x = C x
    rw [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  rw [this, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_C]

lemma charP_E [CharP k p] {j : ℕ} {P : Type u} [NormedField P] [Algebra k P] (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) :
    CharP G.E p :=
  charP_of_injective_ringHom ((G.ψ.comp (algebraMap P G.O)).comp (algebraMap k P)).injective p

lemma isBdd_map_taylor {j : ℕ} {P Q : Type u} [NormedField P] [NormedField Q] (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P)
    (ξ : G.E →+* Q) (hξ : ∀ x, ‖ξ x‖ = ‖x‖) (x : G.E) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map ξ (G.taylor x)) :=
  ⟨‖x‖, fun I => by rw [coeff_map, hξ]; exact G.norm_coeff_taylor_le _ _⟩

theorem exists_agreeWithinDistance_of_mem_fiberThroughOrigin [Fact p.Prime] [CharP k p] (hUU : TaylorMapUniquenessDisplacement.{u} p) {j : ℕ} {P : Type u}
    [NormedField P] [IsUltrametricDist P] [CompleteSpace P] [Algebra k P] (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P)
    (β : Fin j → G.O) (hac : IsAlgClosed P) {Q : Type u} [NormedField Q] [IsUltrametricDist Q]
    [CompleteSpace Q] (ξ : G.E →+* Q) (hξ : IsIsometric ξ) (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖)
    (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ) (hτ0 : ∀ m, constantCoeff (τ m) = 0)
    (hcm : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (map ξ (G.taylor (G.ψ (β m)))) = map i (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
    (a : Fin j → P) (ha : a ∈ Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin fun m => (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) :
    ∃ T : G.E →+* Q, (∀ m, T (G.ψ (G.u m)) = ξ (G.ψ (G.u m)) + Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => i (a l)) (τ m)) ∧
      ∃ d : ℝ, d < 1 ∧ Desingularization.NonarchimedeanAnalysis.Polydisc.AgreeWithinDistance G β d ξ T := by
  have : CharP G.E p := charP_E (k := k) G
  have : CharP Q p := charP_of_injective_ringHom ξ.injective p
  have := hac
  set ia : Fin j → Q := fun l => i (a l) with hia_def
  have hia : ∀ l, ‖ia l‖ < 1 := fun l => by rw [hia_def, hi]; exact ha.1 l
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le hia
  have hA : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ := fun m => ⟨(hτ.1 m).1, by rw [hτ0, norm_zero]; exact hρ0⟩
  set a' : Fin j → Q := fun m => Desingularization.NonarchimedeanAnalysis.evalTsum ia (τ m) with ha'_def
  have ha' : ∀ m, ‖a' m‖ ≤ ρ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_apply_le hA hρ0 hρ1.le hρ
  obtain ⟨φ, hφu, hφc, hφs⟩ := (hUU G.E (Fin j) _ G.opb Q ξ (fun x => (hξ x).le)).2 inferInstance
    G.taylor ⟨G.constantCoeff_taylor, G.taylor_coordinate, G.norm_coeff_taylor_le⟩ a' ρ hρ0 hρ1 ha'
  refine ⟨φ, hφu, ρ, hρ1, ⟨fun x => ⟨hξ x, norm_apply_eq_of_close_isometry hξ hρ1 hφc x⟩, fun c => ?_, fun m => ?_⟩, hφc⟩
  · refine (apply_eq_of_close_of_forall_exists_pow_eq hρ0 hρ1 hφc fun N => ?_).symm
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq c (pow_pos (Fact.out : p.Prime).pos N)
    exact ⟨G.ψ (algebraMap P G.O z), by rw [← map_pow, ← map_pow, hz]⟩
  · have hB := isBdd_map_taylor G ξ hξ (G.ψ (β m))
    have hβb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := (G.O_eq _).1 (β m).2
    have e1 : Desingularization.NonarchimedeanAnalysis.evalTsum ia (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (map ξ (G.taylor (G.ψ (β m))))) =
        Desingularization.NonarchimedeanAnalysis.evalTsum a' (map ξ (G.taylor (G.ψ (β m)))) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp hA hρ0 hρ1 hρ hB
    have e0 : Desingularization.NonarchimedeanAnalysis.evalTsum (0 : Fin j → Q) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (map ξ (G.taylor (G.ψ (β m))))) = ξ (G.ψ (β m)) := by
      rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp hA hρ0 hρ1 (fun _ => by simp [hρ0]) hB]
      have : (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum (0 : Fin j → Q) (τ m)) = 0 := by
        funext m; rw [evalAt_zero, hτ0]; rfl
      rw [this, evalAt_zero, constantCoeff_map, G.constantCoeff_taylor]
    have e2 : Desingularization.NonarchimedeanAnalysis.evalTsum ia (map i (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) = Desingularization.NonarchimedeanAnalysis.evalTsum (0 : Fin j → Q) (map i (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) := by
      rw [hia_def, evalAt_map i hi ha.1 hβb, ha.2 m, evalAt_zero, constantCoeff_map]
    have hsum := (hφs (G.ψ (β m))).tsum_eq
    calc ξ (G.ψ (β m)) = Desingularization.NonarchimedeanAnalysis.evalTsum (0 : Fin j → Q) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (map ξ (G.taylor (G.ψ (β m))))) := e0.symm
      _ = Desingularization.NonarchimedeanAnalysis.evalTsum (0 : Fin j → Q) (map i (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) := by rw [hcm]
      _ = Desingularization.NonarchimedeanAnalysis.evalTsum ia (map i (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) := e2.symm
      _ = Desingularization.NonarchimedeanAnalysis.evalTsum ia (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (map ξ (G.taylor (G.ψ (β m))))) := by rw [hcm]
      _ = Desingularization.NonarchimedeanAnalysis.evalTsum a' (map ξ (G.taylor (G.ψ (β m)))) := e1
      _ = φ (G.ψ (β m)) := by
        rw [← hsum, Desingularization.NonarchimedeanAnalysis.evalTsum]; congr 1

theorem exists_infinite_agreeWithinDistance_of_fiber_infinite [Fact p.Prime] [CharP k p] (hUU : TaylorMapUniquenessDisplacement.{u} p) (hN : IntegralInverseFunction.{u}) {j : ℕ}
    {P : Type u} [NormedField P] [IsUltrametricDist P] [Algebra k P] (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P)
    (β : Fin j → G.O) (hH : Desingularization.NonarchimedeanAnalysis.Polydisc.IsHomogeneousPolydisc k p G β) (hinf : (Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin fun m => (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)).Infinite) :
    ∃ (Q : Type u) (_ : NormedField Q) (_ : IsUltrametricDist Q) (_ : CompleteSpace Q)
      (ξ : G.E →+* Q) (S : Set (G.E →+* Q)), IsIsometric ξ ∧ S.Infinite ∧
      ∀ T ∈ S, ∃ d : ℝ, d < 1 ∧ Desingularization.NonarchimedeanAnalysis.Polydisc.AgreeWithinDistance G β d ξ T := by
  obtain ⟨Q, _, _, _, ξ, g, τ, hbig, hξ, hτ0, hg, hτ, hcm, -, -⟩ := hH.gen
  have : CompleteSpace Q := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete hbig.sph
  have : CompleteSpace P := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete hH.big.sph
  set i : P →+* Q := (g : Q →+* Q).comp ((ξ.comp G.ψ).comp (algebraMap P G.O)) with hi_def
  have hi : ∀ x, ‖i x‖ = ‖x‖ := fun x => by
    simp only [hi_def, RingHom.coe_comp, Function.comp_apply, RingEquiv.coe_toRingHom]
    rw [hg, hξ, norm_psi_algebraMap]
  have hcm' : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (map ξ (G.taylor (G.ψ (β m)))) = map i (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := fun m => by
    rw [hcm m]; ext I; simp [coeff_map, hi_def]
  have key := fun (a : Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin fun m => (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) =>
    exists_agreeWithinDistance_of_mem_fiberThroughOrigin (k := k) hUU G β hH.big.ac ξ hξ i hi τ hτ hτ0 hcm' a a.2
  choose F hFu hFp using key
  have hlin : ‖jacobianAtOrigin τ‖ = 1 := by rw [jacobianAtOrigin_eq_constantCoeff_jacobian]; exact hτ.2
  obtain ⟨-, hinj⟩ := hN j Q τ (fun m => ⟨(hτ.1 m).1, hτ0 m⟩)
    (by intro h; rw [h, norm_zero] at hlin; exact zero_ne_one hlin)
  have hn : ∀ c : Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin (fun m => (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)), ‖fun l => i ((c : Fin j → P) l)‖ < ‖jacobianAtOrigin τ‖ :=
    fun c => by
      rw [hlin]; exact (pi_norm_lt_iff zero_lt_one).2 fun l => by rw [hi]; exact c.2.1 l
  have hFinj : Function.Injective F := by
    intro a b hab
    have h1 : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => i ((a : Fin j → P) l)) (τ m) =
        Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => i ((b : Fin j → P) l)) (τ m) := by
      intro m
      have := congrArg (fun T => T (G.ψ (G.u m))) hab
      simp only [hFu] at this
      exact add_left_cancel this
    have h2 := hinj _ _ (hn a) (hn b) h1
    apply Subtype.ext; funext l
    exact i.injective (congrFun h2 l)
  have : Infinite (Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin fun m => (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) := hinf.to_subtype
  refine ⟨Q, inferInstance, inferInstance, inferInstance, ξ, Set.range F, hξ,
    Set.infinite_range_of_injective hFinj, ?_⟩
  rintro _ ⟨a, rfl⟩; exact hFp a

end Desingularization.SemistableReduction.UniversalPolydiscs.FiniteFibers
