import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.FrobeniusZeroSet
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition MvPowerSeries TensorProduct

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.FirstExtensionCompletion

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [hp : Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n j : ℕ}
variable (T : AffineSemistableModels.ReductionSetting p η n 0 j) (G : GlobalFrame p n P)

lemma constantCoeff_seriesMap (x : P ⊗[k] K) (r : ℕ) (c : Fin r → P) (h : Fin r → K)
    (hx : x = ∑ a, c a ⊗ₜ h a) : MvPowerSeries.constantCoeff (multiplicity T x) = ∑ a, c a * η (h a) := by
  rw [hx, map_sum, map_sum]
  refine Fintype.sum_congr _ _ fun a => ?_
  rw [seriesMap_tmul, MvPowerSeries.smul_eq_C_mul, map_mul, constantCoeff_C, T.vc.const]

lemma projection_sum (g : P ≃ₐ[k] P) (r : ℕ) (c : Fin r → P) (h : Fin r → K) :
    generator g (∑ a, c a ⊗ₜ[k] h a) = ∑ a, g (c a) ⊗ₜ[k] h a := by
  rw [map_sum]; rfl

lemma exists_close_values (g g' : P ≃ₐ[k] P) (r : ℕ) (c : Fin r → P) (h : Fin r → K)
    (hlt : ‖valuation T G (generator g (∑ a, c a ⊗ₜ[k] h a)) - valuation T G (generator g' (∑ a, c a ⊗ₜ[k] h a))‖ < 1) :
    ‖∑ a, g (c a) * η (h a) - ∑ a, g' (c a) * η (h a)‖ < 1 := by
  rw [← map_sub, norm_completedMap, projection_sum, projection_sum, ← Finset.sum_sub_distrib] at hlt
  have e : ∀ a, g (c a) ⊗ₜ[k] h a - g' (c a) ⊗ₜ[k] h a = (g (c a) - g' (c a)) ⊗ₜ[k] h a :=
    fun a => (TensorProduct.sub_tmul _ _ _).symm
  simp_rw [e] at hlt
  have hc := constantCoeff_seriesMap T _ r (fun a => g (c a) - g' (c a)) h rfl
  have hle := norm_coeff_le_supNorm (isBounded_seriesMap T (∑ a, (g (c a) - g' (c a)) ⊗ₜ[k] h a)) 0
  rw [coeff_zero_eq_constantCoeff_apply, hc] at hle
  rw [← Finset.sum_sub_distrib]
  simp_rw [← sub_mul]
  exact lt_of_le_of_lt hle hlt
end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [hp : Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n j : ℕ}
variable (T : AffineSemistableModels.ReductionSetting p η n 0 j) (F : AffineSemistableModels.OrthogonalFrame T) (Δ : AffineSemistableModels.ReductionData F) (G : GlobalFrame p n P) (G' : GlobalFrame p j P)
  (tay' : T.K' →+* series j P) (htl : ∀ x I, ‖coeff I (tay' x)‖ ≤ ‖x‖)
  (hte : ∀ x : T.K', T.taylorExpansion ⟨x, T.le₂ x.2⟩ = subst T.st (tay' x))
  (htc : ∀ x, MvPowerSeries.constantCoeff (tay' x) = x) (htu : ∀ m, tay' (T.u m) = C (T.u m : P) + X m)
  (hbig : LargeAction k P) (z : Fin j → T.K') (hz : IsOrthogonalBasis p z) (hz1 : ∀ m, ‖1 + (z m : P)‖ = 1)
  (d : InitialEndomorphismData T F Δ z) (hO : T.orthogonalComplement) (hBA : AdditiveCurves.BestApproximation.{u}) (tt : Fin j → K)
  (hform : ∀ m, ((firstSection T G G' tay' htl z m : firstExtensionField T G G') : G.E) =
    G.ψ ⟨T.Φ (tt m), (G.O_eq _).2 (hasBoundedCoeffs_series T (tt m))⟩ / G.ψ (algebraMap P G.O (η (tt m))) - 1)

include hte htc htu hbig hz hz1 d hO hBA hform in
theorem finite_range_values (hFin : IsFiniteEndomorphism.{u} p) (hTraceOfWound : traceOfWound.{u} p) (hW : Δ.IsWound)
    (Γ : Subgroup (P ≃ₐ[k] P))
    (hΓ : ∀ g ∈ Γ, MemValueGroup g ∧ woundPresentation T.Φ g ∧ ∀ m, g (η (tt m)) = η (tt m))
    (r : ℕ) (c : Fin r → P) (h : Fin r → K) (hsup : supNorm (∑ a, c a • T.Φ (h a)) ≤ 1) :
    ∃ Tf : Finset P, ∀ g ∈ Γ, ∃ x ∈ Tf, ‖∑ a, g (c a) * η (h a) - x‖ < 1 := by
  classical
  set Z := firstZeroSet T F Δ G G' tay' htl hte htc htu hbig z hz hz1 d hO hBA tt hform with hZ
  have hΓW : ∀ g ∈ Γ, woundPresentation T.Φ g := fun g hg => (hΓ g hg).2.1
  have hopb' : IsOrthogonalBasis p (Sum.elim (fun a => reducedThetaSeries T G G' tay' htl (Δ.Fr.u a))
      (Fin.elim0 : Fin 0 → firstExtensionField T G G')) := by
    have := mem_openBall_reindex (Equiv.sumEmpty (Fin Δ.Fr.j) (Fin 0))
      (mem_openBall_frobenius T F Δ G G' tay' htl hte htu hbig)
    convert this using 2 with x
    rcases x with x | x
    · rfl
    · exact x.elim0
  have hWZ : DimensionThree.IsWound (DimensionThree.reduction Z.F.M Z.F.I) :=
    (hTraceOfWound.1 T.K' (firstExtensionField T G G') (reducedThetaSeries T G G' tay' htl) Δ.Fr.j 0 Δ.Fr.m Δ.Fr.u Fin.elim0 Δ.Fr.M Δ.Fr.I
      (norm_restrictedTranslation T G G' tay' htl hte) Δ.Fr.opb hopb' (fun a => (Δ.Fr.diag a).2) Δ.Fr.tri
      Δ.Fr.deg).mp hW
  have hPc := mem_polydisc T G G'
  have hL := mem_unitLattice T G
  let A := action T G (completedPolynomial T G G') (firstLocalField T G) hPc hL Γ hΓW
  have hmem : ∀ x, valuation T G x ∈ completedPolynomial T G G' ⊔ firstLocalField T G := fun x =>
    range_le_subfield T G (completedPolynomial T G G') (firstLocalField T G) hPc hL _ ⟨x, rfl⟩
  have hΓ₁ : ∀ g ∈ A.range, (∀ y, ‖((g y : ↥(completedPolynomial T G G' ⊔ firstLocalField T G)) : G.E)‖ = ‖(y : G.E)‖) ∧
      (∀ y : (completedPolynomial T G G' ⊔ firstLocalField T G : Subfield G.E), (y : G.E) ∈ firstLocalField T G → g y = y) ∧
      (∀ (y : (completedPolynomial T G G' ⊔ firstLocalField T G : Subfield G.E)) i,
        (y : G.E) = ((firstSection T G G' tay' htl z i : firstExtensionField T G G') : G.E) → g y = y) ∧
      ∀ y : (completedPolynomial T G G' ⊔ firstLocalField T G : Subfield G.E), (y : G.E) ∈ completedPolynomial T G G' →
        ((g y : ↥(completedPolynomial T G G' ⊔ firstLocalField T G)) : G.E) ∈ completedPolynomial T G G' ∧
        (y ≠ 0 → ‖((g y - y : ↥(completedPolynomial T G G' ⊔ firstLocalField T G)) : G.E)‖ < ‖(y : G.E)‖) := by
    rintro _ ⟨γ, rfl⟩
    refine ⟨norm_smul_eq T G _ _ hPc hL Γ hΓW γ, smul_lattice T G _ _ hPc hL Γ hΓW γ, ?_, ?_⟩
    · intro y i hy
      set a : (completedPolynomial T G G' ⊔ firstLocalField T G : Subfield G.E) := ⟨valuation T G ((1 : P) ⊗ₜ[k] tt i), hmem _⟩
      set b : (completedPolynomial T G G' ⊔ firstLocalField T G : Subfield G.E) := ⟨valuation T G (η (tt i) ⊗ₜ[k] (1 : K)), hmem _⟩
      have hy' : y = a / b - 1 := by
        apply Subtype.ext
        rw [hy, hform i]
        push_cast
        simp only [a, b, completedMap_generator, completedMap_const]
      have ha : A γ a = a := Subtype.ext (by
        simp only [A, a]; rw [smul_completedMap, tensorHom_tmul, map_one])
      have hb : A γ b = b := Subtype.ext (by
        simp only [A, b]; rw [smul_completedMap, tensorHom_tmul, (hΓ γ.1 γ.2).2.2 i])
      rw [hy', map_sub, map_div₀, map_one, ha, hb]
    · intro y hy
      obtain ⟨c₀, hc₀⟩ := (hPc _).1 hy
      have hy' : y = ⟨valuation T G (c₀ ⊗ₜ[k] (1 : K)), hmem _⟩ := Subtype.ext (by
        show (y : G.E) = valuation T G (c₀ ⊗ₜ[k] (1 : K)); rw [hc₀, completedMap_const])
      have hA : ((A γ y : ↥(completedPolynomial T G G' ⊔ firstLocalField T G)) : G.E) = G.ψ (algebraMap P G.O (γ.1 c₀)) := by
        rw [hy']; exact smul_const T G _ _ hPc hL Γ hΓW γ c₀ _
      refine ⟨by rw [hA]; exact (hPc _).2 ⟨_, rfl⟩, fun hy0 => ?_⟩
      have hc0 : c₀ ≠ 0 := by
        rintro rfl; apply hy0; apply Subtype.ext; rw [hc₀, map_zero, map_zero]; rfl
      push_cast
      rw [hA, hc₀, ← map_sub, ← map_sub, sectionHom_C, sectionHom_C]
      exact (hΓ γ.1 γ.2).1 c₀ hc0
  set x₀ : P ⊗[k] K := ∑ a, c a ⊗ₜ[k] h a with hx₀
  have hy₀1 : ‖valuation T G x₀‖ ≤ 1 := by
    rw [norm_completedMap, hx₀, map_sum]; simp only [seriesMap_tmul]; exact hsup
  obtain ⟨T₁, hT₁⟩ := hFin G.E Z hWZ A.range hΓ₁ (valuation T G x₀)
    (completedMap_mem_closure T G (completedPolynomial T G G') (firstLocalField T G) hPc hL x₀) hy₀1 (hmem x₀)
  let f : G.E → P := fun t => if hex : ∃ γ : Γ,
      ‖((A γ ⟨valuation T G x₀, hmem x₀⟩ : ↥(completedPolynomial T G G' ⊔ firstLocalField T G)) : G.E) - t‖ < 1 then
    ∑ a, (hex.choose : P ≃ₐ[k] P) (c a) * η (h a) else 0
  refine ⟨T₁.image f, fun g hg => ?_⟩
  obtain ⟨t, ht, hlt⟩ := hT₁ (A ⟨g, hg⟩) ⟨⟨g, hg⟩, rfl⟩
  have hex : ∃ γ : Γ, ‖((A γ ⟨valuation T G x₀, hmem x₀⟩ : ↥(completedPolynomial T G G' ⊔ firstLocalField T G)) : G.E) - t‖ < 1 :=
    ⟨⟨g, hg⟩, hlt⟩
  refine ⟨f t, Finset.mem_image_of_mem f ht, ?_⟩
  have hft : f t = ∑ a, (hex.choose : P ≃ₐ[k] P) (c a) * η (h a) := dif_pos hex
  rw [hft]
  have h2 := hex.choose_spec
  have e1 := smul_completedMap T G _ _ hPc hL Γ hΓW ⟨g, hg⟩ x₀ (hmem x₀)
  have e2 := smul_completedMap T G _ _ hPc hL Γ hΓW hex.choose x₀ (hmem x₀)
  refine exists_close_values T G g hex.choose r c h ?_
  rw [← hx₀, ← e1, ← e2]
  calc _ = ‖(((A ⟨g, hg⟩ ⟨valuation T G x₀, hmem x₀⟩ : ↥(completedPolynomial T G G' ⊔ firstLocalField T G)) : G.E) - t) +
        (t - ((A hex.choose ⟨valuation T G x₀, hmem x₀⟩ : ↥(completedPolynomial T G G' ⊔ firstLocalField T G)) : G.E))‖ := by
          congr 1; ring
    _ ≤ max _ _ := IsUltrametricDist.norm_add_le_max _ _
    _ < 1 := max_lt hlt (by rw [norm_sub_rev]; exact h2)
end

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.FirstExtensionCompletion
