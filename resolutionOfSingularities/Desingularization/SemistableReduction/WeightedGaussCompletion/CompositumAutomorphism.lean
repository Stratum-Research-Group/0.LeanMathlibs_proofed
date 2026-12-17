import Desingularization.SemistableReduction.WeightedGaussCompletion.TensorToField
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition MvPowerSeries TensorProduct

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.ConstantFieldClosure

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n j : ℕ}
variable (T : AffinoidFrames.TangentSetting p η n 0 j) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p n P) (Pc L1 : Subfield G.E)
  (hPc : ∀ x, x ∈ Pc ↔ ∃ c, x = G.ψ (algebraMap P G.O c))
  (hL : ∀ x, x ∈ L1 ↔ ∃ h, x = G.ψ ⟨T.Φ h, (G.O_eq _).2 (isBounded_tangent T h)⟩)

lemma tensorToField_tmul_one (c : P) : tensorToField T G (c ⊗ₜ (1 : K)) = G.ψ (algebraMap P G.O c) := by
  rw [tensorToField_apply]
  congr 1
  apply Subtype.ext
  change tensorLiftTangent T (c ⊗ₜ 1) = algebraMap P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) c
  rw [tensorLiftTangent_tmul, map_one, Algebra.smul_def, mul_one]

lemma tensorToField_one_tmul (h : K) : tensorToField T G ((1 : P) ⊗ₜ h) = G.ψ ⟨T.Φ h, (G.O_eq _).2 (isBounded_tangent T h)⟩ := by
  rw [tensorToField_apply]
  congr 1
  apply Subtype.ext
  change tensorLiftTangent T (1 ⊗ₜ h) = T.Φ h
  rw [tensorLiftTangent_tmul, one_smul]

lemma tensorToField_tmul_eq_mul (c : P) (h : K) : tensorToField T G (c ⊗ₜ h) = tensorToField T G (c ⊗ₜ (1 : K)) * tensorToField T G ((1 : P) ⊗ₜ h) := by
  rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

include hPc hL in
lemma tensorToField_mem_closure_union (x : P ⊗[k] K) : tensorToField T G x ∈ Subring.closure ((Pc : Set G.E) ∪ L1) := by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact Subring.zero_mem _
  | tmul c h =>
    rw [tensorToField_tmul_eq_mul]
    refine Subring.mul_mem _ (Subring.subset_closure (Or.inl ?_)) (Subring.subset_closure (Or.inr ?_))
    · exact SetLike.mem_coe.mpr ((hPc _).2 ⟨c, tensorToField_tmul_one T G c⟩)
    · exact SetLike.mem_coe.mpr ((hL _).2 ⟨h, tensorToField_one_tmul T G h⟩)
  | add x y hx hy => rw [map_add]; exact Subring.add_mem _ hx hy

include hPc hL in
lemma mem_sup_of_mem_range_tensorToField : ∀ y ∈ (tensorToField T G).range, y ∈ Pc ⊔ L1 := by
  rintro _ ⟨x, rfl⟩
  have h1 := tensorToField_mem_closure_union T G Pc L1 hPc hL x
  have h2 : Subring.closure ((Pc : Set G.E) ∪ L1) ≤ (Pc ⊔ L1).toSubring :=
    Subring.closure_le.mpr (Set.union_subset (fun z hz => (le_sup_left : Pc ≤ Pc ⊔ L1) hz)
      (fun z hz => (le_sup_right : L1 ≤ Pc ⊔ L1) hz))
  exact h2 h1

include hPc hL in
lemma exists_eq_div_of_mem_sup : ∀ z ∈ Pc ⊔ L1, ∃ a ∈ (tensorToField T G).range, ∃ b ∈ (tensorToField T G).range, z = a / b := by
  intro z hz
  have hle : Pc ⊔ L1 ≤ Subfield.closure ((Pc : Set G.E) ∪ L1) :=
    sup_le (fun x hx => Subfield.subset_closure (Or.inl hx))
      (fun x hx => Subfield.subset_closure (Or.inr hx))
  obtain ⟨a, ha, b, hb, e⟩ := Subfield.mem_closure_iff.mp (hle hz)
  have hcl : Subring.closure ((Pc : Set G.E) ∪ L1) ≤ (tensorToField T G).range := by
    rw [Subring.closure_le]
    rintro x (hx | hx)
    · obtain ⟨c, rfl⟩ := (hPc x).1 hx; exact ⟨_, tensorToField_tmul_one T G c⟩
    · obtain ⟨h, rfl⟩ := (hL x).1 hx; exact ⟨_, tensorToField_one_tmul T G h⟩
  exact ⟨a, hcl ha, b, hcl hb, e.symm⟩
end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n j : ℕ}
variable (T : AffinoidFrames.TangentSetting p η n 0 j) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p n P) (Pc L1 : Subfield G.E)
  (hPc : ∀ x, x ∈ Pc ↔ ∃ c, x = G.ψ (algebraMap P G.O c))
  (hL : ∀ x, x ∈ L1 ↔ ∃ h, x = G.ψ ⟨T.Φ h, (G.O_eq _).2 (isBounded_tangent T h)⟩)
  (Γ : Subgroup (P ≃ₐ[k] P)) (hΓ : ∀ g ∈ Γ, PreservesSupNorm T.Φ g)

noncomputable def supFieldAutHom : Γ →* ((Pc ⊔ L1 : Subfield G.E) ≃+* (Pc ⊔ L1 : Subfield G.E)) :=
  (fractionFieldAutHom (tensorToField T G).range (Pc ⊔ L1) (mem_sup_of_mem_range_tensorToField T G Pc L1 hPc hL)
    (exists_eq_div_of_mem_sup T G Pc L1 hPc hL)).comp (rangeAutHom T G Γ hΓ)

lemma supFieldAutHom_apply_tensorToField (g : Γ) (x : P ⊗[k] K) (hx : tensorToField T G x ∈ Pc ⊔ L1) :
    ((supFieldAutHom T G Pc L1 hPc hL Γ hΓ g ⟨tensorToField T G x, hx⟩ : (Pc ⊔ L1 : Subfield G.E)) : G.E) =
      tensorToField T G (tensorCongrLeft g.1 x) := by
  have := fractionFieldAutHom_apply_coe (tensorToField T G).range (Pc ⊔ L1) (mem_sup_of_mem_range_tensorToField T G Pc L1 hPc hL)
    (exists_eq_div_of_mem_sup T G Pc L1 hPc hL) (rangeAutHom T G Γ hΓ g) ⟨tensorToField T G x, x, rfl⟩
  change _ = ((⟨tensorToField T G (tensorCongrLeft g.1 x), _, rfl⟩ : (tensorToField T G).range) : G.E)
  rw [← rangeAut_apply T G g.1 (hΓ g.1 g.2) x]
  exact this

lemma norm_supFieldAutHom (g : Γ) (y : (Pc ⊔ L1 : Subfield G.E)) :
    ‖((supFieldAutHom T G Pc L1 hPc hL Γ hΓ g y : (Pc ⊔ L1 : Subfield G.E)) : G.E)‖ = ‖(y : G.E)‖ := by
  obtain ⟨a, ha, b, hb, hy⟩ := exists_eq_div_of_mem_sup T G Pc L1 hPc hL y y.2
  have := fractionFieldAutHom_apply_div (tensorToField T G).range (Pc ⊔ L1) (mem_sup_of_mem_range_tensorToField T G Pc L1 hPc hL)
    (exists_eq_div_of_mem_sup T G Pc L1 hPc hL) (rangeAutHom T G Γ hΓ g) y ⟨a, ha⟩ ⟨b, hb⟩ hy
  have e2 : supFieldAutHom T G Pc L1 hPc hL Γ hΓ g y = fractionFieldAutHom (tensorToField T G).range (Pc ⊔ L1)
      (mem_sup_of_mem_range_tensorToField T G Pc L1 hPc hL) (exists_eq_div_of_mem_sup T G Pc L1 hPc hL) (rangeAutHom T G Γ hΓ g) y := rfl
  rw [e2, this, norm_div, hy, norm_div]
  change ‖((rangeAut T G g.1 (hΓ g.1 g.2) ⟨a, ha⟩ : (tensorToField T G).range) : G.E)‖ /
    ‖((rangeAut T G g.1 (hΓ g.1 g.2) ⟨b, hb⟩ : (tensorToField T G).range) : G.E)‖ = _
  rw [norm_rangeAut, norm_rangeAut]

lemma supFieldAutHom_eq_self_of_mem_right (g : Γ) (y : (Pc ⊔ L1 : Subfield G.E)) (hy : (y : G.E) ∈ L1) :
    supFieldAutHom T G Pc L1 hPc hL Γ hΓ g y = y := by
  obtain ⟨h, hh⟩ := (hL _).1 hy
  have hx : tensorToField T G ((1 : P) ⊗ₜ h) ∈ Pc ⊔ L1 := by rw [tensorToField_one_tmul, ← hh]; exact y.2
  have e : y = ⟨tensorToField T G ((1 : P) ⊗ₜ h), hx⟩ := Subtype.ext (by
    show (y : G.E) = tensorToField T G ((1 : P) ⊗ₜ h)
    rw [tensorToField_one_tmul, hh])
  rw [e]
  apply Subtype.ext
  rw [supFieldAutHom_apply_tensorToField, tensorCongrLeft_tmul, map_one]

lemma supFieldAutHom_apply_tmul_one (g : Γ) (c : P) (hc : tensorToField T G (c ⊗ₜ (1 : K)) ∈ Pc ⊔ L1) :
    ((supFieldAutHom T G Pc L1 hPc hL Γ hΓ g ⟨_, hc⟩ : (Pc ⊔ L1 : Subfield G.E)) : G.E) =
      G.ψ (algebraMap P G.O (g.1 c)) := by
  rw [supFieldAutHom_apply_tensorToField, tensorCongrLeft_tmul, tensorToField_tmul_one]
end

end Desingularization.SemistableReduction.AdditivePolynomials.ConstantFieldClosure
