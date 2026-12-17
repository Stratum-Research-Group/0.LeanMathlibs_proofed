import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.CloseEndomorphisms
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.FiberFiniteness
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

variable {k : Type u} [Field k] {p : ℕ}

lemma norm_comp_algHom {j : ℕ} {P : Type u} [NormedField P] (G : GlobalFrame p j P) (x : P) :
    ‖G.ψ (algebraMap P G.O x)‖ = ‖x‖ := by
  rw [G.iso]
  have hC : ((algebraMap P G.O x : G.O) : series j P) = C x := by
    show algebraMap P (series j P) x = C x
    rw [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  rw [hC, supNorm_C]

lemma charP_extension [CharP k p] {j : ℕ} {P : Type u} [NormedField P] [Algebra k P] (G : GlobalFrame p j P) :
    CharP G.E p :=
  charP_of_injective_ringHom ((G.ψ.comp (algebraMap P G.O)).comp (algebraMap k P)).injective p

lemma hasBoundedCoeffs_base {j : ℕ} {P Q : Type u} [NormedField P] [NormedField Q] (G : GlobalFrame p j P)
    (ξ : G.E →+* Q) (hξ : ∀ x, ‖ξ x‖ = ‖x‖) (x : G.E) : IsBounded (map ξ (G.taylor x)) :=
  ⟨‖x‖, fun I => by rw [coeff_map, hξ]; exact G.taylor_le _ _⟩

theorem exists_point_partner [Fact p.Prime] [CharP k p] (hUU : unitSubgroup.{u} p) {j : ℕ} {P : Type u}
    [NormedField P] [IsUltrametricDist P] [CompleteSpace P] [Algebra k P] (G : GlobalFrame p j P)
    (β : Fin j → G.O) (hac : IsAlgClosed P) {Q : Type u} [NormedField Q] [IsUltrametricDist Q]
    [CompleteSpace Q] (ξ : G.E →+* Q) (hξ : iso ξ) (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖)
    (τ : Fin j → series j Q) (hτ : IsAutomorphism τ) (hτ0 : ∀ m, constantCoeff (τ m) = 0)
    (hcm : ∀ m, comparison τ (map ξ (G.taylor (G.ψ (β m)))) = map i (β m : series j P))
    (a : Fin j → P) (ha : a ∈ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.fiber fun m => (β m : series j P)) :
    ∃ T : G.E →+* Q, (∀ m, T (G.ψ (G.u m)) = ξ (G.ψ (G.u m)) + evalAt (fun l => i (a l)) (τ m)) ∧
      ∃ d : ℝ, d < 1 ∧ partner G β d ξ T := by
  have : CharP G.E p := charP_extension (k := k) G
  have : CharP Q p := charP_of_injective_ringHom ξ.injective p
  have := hac
  set ia : Fin j → Q := fun l => i (a l) with hia_def
  have hia : ∀ l, ‖ia l‖ < 1 := fun l => by rw [hia_def, hi]; exact ha.1 l
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := exists_radius hia
  have hA : IsAdmissible ρ τ := fun m => ⟨(hτ.1 m).1, by rw [hτ0, norm_zero]; exact hρ0⟩
  set a' : Fin j → Q := fun m => evalAt ia (τ m) with ha'_def
  have ha' : ∀ m, ‖a' m‖ ≤ ρ := norm_evalAt_le hA hρ0 hρ1.le hρ
  obtain ⟨φ, hφu, hφc, hφs⟩ := (hUU G.E (Fin j) _ G.opb Q ξ (fun x => (hξ x).le)).2 inferInstance
    G.taylor ⟨G.taylor_coeff, G.taylor_unit, G.taylor_le⟩ a' ρ hρ0 hρ1 ha'
  refine ⟨φ, hφu, ρ, hρ1, ⟨fun x => ⟨hξ x, bijective_of_close hξ hρ1 hφc x⟩, fun c => ?_, fun m => ?_⟩, hφc⟩
  · refine (eq_of_close_pow hρ0 hρ1 hφc fun N => ?_).symm
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq c (pow_pos (Fact.out : p.Prime).pos N)
    exact ⟨G.ψ (algebraMap P G.O z), by rw [← map_pow, ← map_pow, hz]⟩
  · have hB := hasBoundedCoeffs_base G ξ hξ (G.ψ (β m))
    have hβb : IsBounded (β m : series j P) := (G.O_eq _).1 (β m).2
    have e1 : evalAt ia (comparison τ (map ξ (G.taylor (G.ψ (β m))))) =
        evalAt a' (map ξ (G.taylor (G.ψ (β m)))) := evalAt_comp hA hρ0 hρ1 hρ hB
    have e0 : evalAt (0 : Fin j → Q) (comparison τ (map ξ (G.taylor (G.ψ (β m))))) = ξ (G.ψ (β m)) := by
      rw [evalAt_comp hA hρ0 hρ1 (fun _ => by simp [hρ0]) hB]
      have hz : (fun m => evalAt (0 : Fin j → Q) (τ m)) = 0 := by
        funext m; rw [evalAt_zero_point, hτ0]; rfl
      rw [hz, evalAt_zero_point, constantCoeff_map, G.taylor_coeff]
    have e2 : evalAt ia (map i (β m : series j P)) = evalAt (0 : Fin j → Q) (map i (β m : series j P)) := by
      rw [hia_def, evalAt_map i hi ha.1 hβb, ha.2 m, evalAt_zero_point, constantCoeff_map]
    have hsum := (hφs (G.ψ (β m))).tsum_eq
    calc ξ (G.ψ (β m)) = evalAt (0 : Fin j → Q) (comparison τ (map ξ (G.taylor (G.ψ (β m))))) := e0.symm
      _ = evalAt (0 : Fin j → Q) (map i (β m : series j P)) := by rw [hcm]
      _ = evalAt ia (map i (β m : series j P)) := e2.symm
      _ = evalAt ia (comparison τ (map ξ (G.taylor (G.ψ (β m))))) := by rw [hcm]
      _ = evalAt a' (map ξ (G.taylor (G.ψ (β m)))) := e1
      _ = φ (G.ψ (β m)) := by
        rw [← hsum, evalAt]; congr 1

theorem exists_fiber_partner [Fact p.Prime] [CharP k p] (hUU : unitSubgroup.{u} p) (hN : NewtonPolygon.{u}) {j : ℕ}
    {P : Type u} [NormedField P] [IsUltrametricDist P] [Algebra k P] (G : GlobalFrame p j P)
    (β : Fin j → G.O) (hH : PropertyDatum k p G β) (hinf : (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.fiber fun m => (β m : series j P)).Infinite) :
    ∃ (Q : Type u) (_ : NormedField Q) (_ : IsUltrametricDist Q) (_ : CompleteSpace Q)
      (ξ : G.E →+* Q) (S : Set (G.E →+* Q)), iso ξ ∧ S.Infinite ∧
      ∀ T ∈ S, ∃ d : ℝ, d < 1 ∧ partner G β d ξ T := by
  obtain ⟨Q, _, _, _, ξ, g, τ, hbig, hξ, hτ0, hg, hτ, hcm, -, -⟩ := hH.gen
  have : CompleteSpace Q := completeSpace_of_sphericallyComplete hbig.sph
  have : CompleteSpace P := completeSpace_of_sphericallyComplete hH.big.sph
  set i : P →+* Q := (g : Q →+* Q).comp ((ξ.comp G.ψ).comp (algebraMap P G.O)) with hi_def
  have hi : ∀ x, ‖i x‖ = ‖x‖ := fun x => by
    simp only [hi_def, RingHom.coe_comp, Function.comp_apply, RingEquiv.coe_toRingHom]
    rw [hg, hξ, norm_comp_algHom]
  have hcm' : ∀ m, comparison τ (map ξ (G.taylor (G.ψ (β m)))) = map i (β m : series j P) := fun m => by
    rw [hcm m]; ext I; simp [coeff_map, hi_def]
  have key := fun (a : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.fiber fun m => (β m : series j P)) =>
    exists_point_partner (k := k) hUU G β hH.big.ac ξ hξ i hi τ hτ hτ0 hcm' a a.2
  choose F hFu hFp using key
  have hlin : ‖linearPart τ‖ = 1 := by rw [linearPart_eq_jacobian]; exact hτ.2
  obtain ⟨-, hinj⟩ := hN j Q τ (fun m => ⟨(hτ.1 m).1, hτ0 m⟩)
    (by intro h; rw [h, norm_zero] at hlin; exact zero_ne_one hlin)
  have hn : ∀ c : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.fiber (fun m => (β m : series j P)), ‖fun l => i ((c : Fin j → P) l)‖ < ‖linearPart τ‖ :=
    fun c => by
      rw [hlin]; exact (pi_norm_lt_iff zero_lt_one).2 fun l => by rw [hi]; exact c.2.1 l
  have hFinj : Function.Injective F := by
    intro a b hab
    have h1 : ∀ m, evalAt (fun l => i ((a : Fin j → P) l)) (τ m) =
        evalAt (fun l => i ((b : Fin j → P) l)) (τ m) := by
      intro m
      have hm := congrArg (fun T => T (G.ψ (G.u m))) hab
      simp only [hFu] at hm
      exact add_left_cancel hm
    have h2 := hinj _ _ (hn a) (hn b) h1
    apply Subtype.ext
    funext l
    exact i.injective (congrFun h2 l)
  have : Infinite (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.fiber fun m => (β m : series j P)) := hinf.to_subtype
  refine ⟨Q, inferInstance, inferInstance, inferInstance, ξ, Set.range F, hξ,
    Set.infinite_range_of_injective hFinj, ?_⟩
  rintro _ ⟨a, rfl⟩
  exact hFp a

end Desingularization.SemistableReduction.RegularModels.HullDynamics.FiberFiniteness
