import Desingularization.SemistableReduction.WeightedGaussCompletion.CoefficientFieldFrame
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition MvPowerSeries TensorProduct

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.ConstantFieldClosure

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [hp : Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n j : ℕ}
variable (T : AffinoidFrames.TangentSetting p η n 0 j) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p n P)

lemma constantCoeff_tensorLiftTangent (x : P ⊗[k] K) (r : ℕ) (c : Fin r → P) (h : Fin r → K)
    (hx : x = ∑ a, c a ⊗ₜ h a) : constantCoeff (tensorLiftTangent T x) = ∑ a, c a * η (h a) := by
  rw [hx, map_sum, map_sum]
  refine Fintype.sum_congr _ _ fun a => ?_
  rw [tensorLiftTangent_tmul, MvPowerSeries.smul_eq_C_mul, map_mul, constantCoeff_C, T.vc.const]

lemma tensorCongrLeft_sum_tmul (g : P ≃ₐ[k] P) (r : ℕ) (c : Fin r → P) (h : Fin r → K) :
    tensorCongrLeft g (∑ a, c a ⊗ₜ[k] h a) = ∑ a, g (c a) ⊗ₜ[k] h a := by
  rw [map_sum]; rfl

lemma norm_sum_sub_lt_one_of_norm_tensorToField_sub_lt_one (g g' : P ≃ₐ[k] P) (r : ℕ) (c : Fin r → P) (h : Fin r → K)
    (hlt : ‖tensorToField T G (tensorCongrLeft g (∑ a, c a ⊗ₜ[k] h a)) - tensorToField T G (tensorCongrLeft g' (∑ a, c a ⊗ₜ[k] h a))‖ < 1) :
    ‖∑ a, g (c a) * η (h a) - ∑ a, g' (c a) * η (h a)‖ < 1 := by
  rw [← map_sub, norm_tensorToField, tensorCongrLeft_sum_tmul, tensorCongrLeft_sum_tmul, ← Finset.sum_sub_distrib] at hlt
  have e : ∀ a, g (c a) ⊗ₜ[k] h a - g' (c a) ⊗ₜ[k] h a = (g (c a) - g' (c a)) ⊗ₜ[k] h a :=
    fun a => (TensorProduct.sub_tmul _ _ _).symm
  simp_rw [e] at hlt
  have hc := constantCoeff_tensorLiftTangent T _ r (fun a => g (c a) - g' (c a)) h rfl
  have hle := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (isBdd_tensorLiftTangent T (∑ a, (g (c a) - g' (c a)) ⊗ₜ[k] h a)) 0
  rw [coeff_zero_eq_constantCoeff_apply, hc] at hle
  rw [← Finset.sum_sub_distrib]
  simp_rw [← sub_mul]
  exact lt_of_le_of_lt hle hlt
end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [hp : Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n j : ℕ}
variable (T : AffinoidFrames.TangentSetting p η n 0 j) (F : AffinoidFrames.OrthonormalFlagFrame T) (Δ : AffinoidFrames.FramedDatum F) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p n P) (G' : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P)
  (tay' : T.K' →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (htl : ∀ x I, ‖coeff I (tay' x)‖ ≤ ‖x‖)
  (hte : ∀ x : T.K', T.taylor ⟨x, T.le₂ x.2⟩ = subst T.st (tay' x))
  (htc : ∀ x, constantCoeff (tay' x) = x) (htu : ∀ m, tay' (T.u m) = C (T.u m : P) + X m)
  (hbig : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (z : Fin j → T.K') (hz : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p z) (hz1 : ∀ m, ‖1 + (z m : P)‖ = 1)
  (d : SeparableTranscendenceData T F Δ z) (hO : T.OrthonormalPreserved) (hBA : AlgClosedValuedFields.ExistsBestApproximation.{u}) (tt : Fin j → K)
  (hform : ∀ m, ((thetaDiffQuotient T G G' tay' htl z m : extensionHomRange T G G') : G.E) =
    G.ψ ⟨T.Φ (tt m), (G.O_eq _).2 (isBounded_tangent T (tt m))⟩ / G.ψ (algebraMap P G.O (η (tt m))) - 1)

include hte htc htu hbig hz hz1 d hO hBA hform in
theorem exists_finset_norm_sub_lt_one_of_supNorm_le_one (hFin : FiniteOrbitsOnResidueClasses.{u} p) (hWoundInvariance : IsWoundInvariance.{u} p) (hW : Δ.IsWound)
    (Γ : Subgroup (P ≃ₐ[k] P))
    (hΓ : ∀ g ∈ Γ, Desingularization.NonarchimedeanAnalysis.TrivialOnGraded g ∧ PreservesSupNorm T.Φ g ∧ ∀ m, g (η (tt m)) = η (tt m))
    (r : ℕ) (c : Fin r → P) (h : Fin r → K) (hsup : Desingularization.NonarchimedeanAnalysis.supNorm (∑ a, c a • T.Φ (h a)) ≤ 1) :
    ∃ Tf : Finset P, ∀ g ∈ Γ, ∃ x ∈ Tf, ‖∑ a, g (c a) * η (h a) - x‖ < 1 := by
  classical
  set Z := thetaReductionSetup T F Δ G G' tay' htl hte htc htu hbig z hz hz1 d hO hBA tt hform with hZ
  have hΓW : ∀ g ∈ Γ, PreservesSupNorm T.Φ g := fun g hg => (hΓ g hg).2.1
  have hopb' : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (Sum.elim (fun a => thetaCoeffField T G G' tay' htl (Δ.Fr.u a))
      (Fin.elim0 : Fin 0 → extensionHomRange T G G')) := by
    have := orthogonalPBasis_comp_equiv (Equiv.sumEmpty (Fin Δ.Fr.j) (Fin 0))
      (isOrthonormalPBasis_thetaCoeffField_pBasis T F Δ G G' tay' htl hte htu hbig)
    convert this using 2 with x
    rcases x with x | x
    · rfl
    · exact x.elim0
  have hWZ : UnipotentFrames.IsWound (UnipotentFrames.initialReductions Z.F.M Z.F.I) :=
    (hWoundInvariance.1 T.K' (extensionHomRange T G G') (thetaCoeffField T G G' tay' htl) Δ.Fr.j 0 Δ.Fr.m Δ.Fr.u Fin.elim0 Δ.Fr.M Δ.Fr.I
      (norm_thetaCoeffField T G G' tay' htl hte) Δ.Fr.opb hopb' (fun a => (Δ.Fr.diag a).2) Δ.Fr.tri
      Δ.Fr.deg).mp hW
  have hPc := mem_constFieldMap_iff T G G'
  have hL := mem_thetaImageField_iff T G
  let A := supFieldAutHom T G (constFieldMap T G G') (thetaImageField T G) hPc hL Γ hΓW
  have hmem : ∀ x, tensorToField T G x ∈ constFieldMap T G G' ⊔ thetaImageField T G := fun x =>
    mem_sup_of_mem_range_tensorToField T G (constFieldMap T G G') (thetaImageField T G) hPc hL _ ⟨x, rfl⟩
  have hΓ₁ : ∀ g ∈ A.range, (∀ y, ‖((g y : ↥(constFieldMap T G G' ⊔ thetaImageField T G)) : G.E)‖ = ‖(y : G.E)‖) ∧
      (∀ y : (constFieldMap T G G' ⊔ thetaImageField T G : Subfield G.E), (y : G.E) ∈ thetaImageField T G → g y = y) ∧
      (∀ (y : (constFieldMap T G G' ⊔ thetaImageField T G : Subfield G.E)) i,
        (y : G.E) = ((thetaDiffQuotient T G G' tay' htl z i : extensionHomRange T G G') : G.E) → g y = y) ∧
      ∀ y : (constFieldMap T G G' ⊔ thetaImageField T G : Subfield G.E), (y : G.E) ∈ constFieldMap T G G' →
        ((g y : ↥(constFieldMap T G G' ⊔ thetaImageField T G)) : G.E) ∈ constFieldMap T G G' ∧
        (y ≠ 0 → ‖((g y - y : ↥(constFieldMap T G G' ⊔ thetaImageField T G)) : G.E)‖ < ‖(y : G.E)‖) := by
    rintro _ ⟨γ, rfl⟩
    refine ⟨norm_supFieldAutHom T G _ _ hPc hL Γ hΓW γ, supFieldAutHom_eq_self_of_mem_right T G _ _ hPc hL Γ hΓW γ, ?_, ?_⟩
    · intro y i hy
      set a : (constFieldMap T G G' ⊔ thetaImageField T G : Subfield G.E) := ⟨tensorToField T G ((1 : P) ⊗ₜ[k] tt i), hmem _⟩
      set b : (constFieldMap T G G' ⊔ thetaImageField T G : Subfield G.E) := ⟨tensorToField T G (η (tt i) ⊗ₜ[k] (1 : K)), hmem _⟩
      have hy' : y = a / b - 1 := by
        apply Subtype.ext
        rw [hy, hform i]
        push_cast
        simp only [a, b, tensorToField_one_tmul, tensorToField_tmul_one]
      have ha : A γ a = a := Subtype.ext (by
        simp only [A, a]; rw [supFieldAutHom_apply_tensorToField, tensorCongrLeft_tmul, map_one])
      have hb : A γ b = b := Subtype.ext (by
        simp only [A, b]; rw [supFieldAutHom_apply_tensorToField, tensorCongrLeft_tmul, (hΓ γ.1 γ.2).2.2 i])
      rw [hy', map_sub, map_div₀, map_one, ha, hb]
    · intro y hy
      obtain ⟨c₀, hc₀⟩ := (hPc _).1 hy
      have hy' : y = ⟨tensorToField T G (c₀ ⊗ₜ[k] (1 : K)), hmem _⟩ := Subtype.ext (by
        show (y : G.E) = tensorToField T G (c₀ ⊗ₜ[k] (1 : K)); rw [hc₀, tensorToField_tmul_one])
      have hA : ((A γ y : ↥(constFieldMap T G G' ⊔ thetaImageField T G)) : G.E) = G.ψ (algebraMap P G.O (γ.1 c₀)) := by
        rw [hy']; exact supFieldAutHom_apply_tmul_one T G _ _ hPc hL Γ hΓW γ c₀ _
      refine ⟨by rw [hA]; exact (hPc _).2 ⟨_, rfl⟩, fun hy0 => ?_⟩
      have hc0 : c₀ ≠ 0 := by
        rintro rfl; apply hy0; apply Subtype.ext; rw [hc₀, map_zero, map_zero]; rfl
      push_cast
      rw [hA, hc₀, ← map_sub, ← map_sub, norm_psi_algebraMap, norm_psi_algebraMap]
      exact (hΓ γ.1 γ.2).1 c₀ hc0
  set x₀ : P ⊗[k] K := ∑ a, c a ⊗ₜ[k] h a with hx₀
  have hy₀1 : ‖tensorToField T G x₀‖ ≤ 1 := by
    rw [norm_tensorToField, hx₀, map_sum]; simp only [tensorLiftTangent_tmul]; exact hsup
  obtain ⟨T₁, hT₁⟩ := hFin G.E Z hWZ A.range hΓ₁ (tensorToField T G x₀)
    (tensorToField_mem_closure_union T G (constFieldMap T G G') (thetaImageField T G) hPc hL x₀) hy₀1 (hmem x₀)
  let f : G.E → P := fun t => if hex : ∃ γ : Γ,
      ‖((A γ ⟨tensorToField T G x₀, hmem x₀⟩ : ↥(constFieldMap T G G' ⊔ thetaImageField T G)) : G.E) - t‖ < 1 then
    ∑ a, (hex.choose : P ≃ₐ[k] P) (c a) * η (h a) else 0
  refine ⟨T₁.image f, fun g hg => ?_⟩
  obtain ⟨t, ht, hlt⟩ := hT₁ (A ⟨g, hg⟩) ⟨⟨g, hg⟩, rfl⟩
  have hex : ∃ γ : Γ, ‖((A γ ⟨tensorToField T G x₀, hmem x₀⟩ : ↥(constFieldMap T G G' ⊔ thetaImageField T G)) : G.E) - t‖ < 1 :=
    ⟨⟨g, hg⟩, hlt⟩
  refine ⟨f t, Finset.mem_image_of_mem f ht, ?_⟩
  have hft : f t = ∑ a, (hex.choose : P ≃ₐ[k] P) (c a) * η (h a) := dif_pos hex
  rw [hft]
  have h2 := hex.choose_spec
  have e1 := supFieldAutHom_apply_tensorToField T G _ _ hPc hL Γ hΓW ⟨g, hg⟩ x₀ (hmem x₀)
  have e2 := supFieldAutHom_apply_tensorToField T G _ _ hPc hL Γ hΓW hex.choose x₀ (hmem x₀)
  refine norm_sum_sub_lt_one_of_norm_tensorToField_sub_lt_one T G g hex.choose r c h ?_
  rw [← hx₀, ← e1, ← e2]
  calc _ = ‖(((A ⟨g, hg⟩ ⟨tensorToField T G x₀, hmem x₀⟩ : ↥(constFieldMap T G G' ⊔ thetaImageField T G)) : G.E) - t) +
        (t - ((A hex.choose ⟨tensorToField T G x₀, hmem x₀⟩ : ↥(constFieldMap T G G' ⊔ thetaImageField T G)) : G.E))‖ := by
          congr 1; ring
    _ ≤ max _ _ := IsUltrametricDist.norm_add_le_max _ _
    _ < 1 := max_lt hlt (by rw [norm_sub_rev]; exact h2)
end

end Desingularization.SemistableReduction.AdditivePolynomials.ConstantFieldClosure
