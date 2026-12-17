import Desingularization.CompleteValuedFields.CloseIsometricHoms
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents

section
open Desingularization.NonarchimedeanAnalysis.Polydisc
variable {p j : ℕ} [Fact p.Prime] {P : Type u} [NormedField P] [IsUltrametricDist P] [CharP P p]
  [PerfectRing P p] {G : GaussField p j P} (β : Fin j → G.O)
  {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q] [IsAlgClosed Q]

noncomputable def scaledDifference (S T : G.E →+* Q) (π : G.E) : Fin j → Q :=
  fun m => (T (G.ψ (G.u m)) - S (G.ψ (G.u m))) / S π

lemma apply_mem_subfieldAdjoin (S T : G.E →+* Q) (π : G.E) (x : G.E) : S x ∈ subfieldAdjoin S (scaledDifference S T π) :=
  Subfield.subset_closure (Or.inl ⟨x, rfl⟩)

lemma apply_coordinate_eq_add_scaledDifference {S T : G.E →+* Q} {π : G.E} (hSπ : S π ≠ 0) (m : Fin j) :
    T (G.ψ (G.u m)) = S (G.ψ (G.u m)) + S π * scaledDifference S T π m := by
  simp only [scaledDifference]
  field_simp
  ring

lemma isClosed_and_isOrthonormalPBasis_subfieldAdjoin (hFB : OrthoPBasisPreservedBySeparableAdjoin.{u} p) (hFZ : FiniteSeparableCommonZeros.{u})
    (hj : HasConstantNorm (jacobian fun m => (β m : MvPowerSeries (Fin j) P)))
    {S T : G.E →+* Q} (hS : ∀ x, ‖S x‖ = ‖x‖) (hT : ∀ x, ‖T x‖ = ‖x‖) {d : ℝ} (hd0 : 0 ≤ d)
    (hd1 : d < 1) (hd : ∀ x, ‖T x - S x‖ ≤ d * ‖x‖) (hβ : ∀ i, T (G.ψ (β i)) = S (G.ψ (β i)))
    (π : G.E) (hπ0 : 0 < ‖π‖) (hπ1 : ‖π‖ < 1)
    (hr : ∀ m, ‖T (G.ψ (G.u m)) - S (G.ψ (G.u m))‖ ≤ ‖π‖)
    (hmin : ∀ (hTL : ∀ x, T x ∈ subfieldAdjoin S (scaledDifference S T π)) (σ : subfieldAdjoin S (scaledDifference S T π) →+* Q),
      (∀ y, ‖σ y‖ = ‖(y : Q)‖) → (∀ x, σ ⟨S x, apply_mem_subfieldAdjoin S T π x⟩ = S x) →
      (∀ m, ‖σ ⟨T (G.ψ (G.u m)), hTL _⟩ - T (G.ψ (G.u m))‖ < ‖π‖) →
      ∀ m, σ ⟨T (G.ψ (G.u m)), hTL _⟩ = T (G.ψ (G.u m))) :
    ∃ hTL : ∀ x, T x ∈ subfieldAdjoin S (scaledDifference S T π), IsClosed (subfieldAdjoin S (scaledDifference S T π) : Set Q) ∧
      IsOrthonormalPBasis p fun m => (⟨S (G.ψ (G.u m)), apply_mem_subfieldAdjoin S T π _⟩ : subfieldAdjoin S (scaledDifference S T π)) := by
  have := charP_field G
  have hSπ : S π ≠ 0 := by
    rw [← norm_pos_iff, hS]
    exact hπ0
  letI nnf : NontriviallyNormedField G.E :=
    NontriviallyNormedField.ofNormNeOne ⟨π, norm_pos_iff.mp hπ0, hπ1.ne⟩
  letI : Algebra G.E Q := S.toAlgebra
  set z := scaledDifference S T π with hz
  have hzz := zero_differenceSystem_of_close β hS π hπ0 T (fun x => (hT x).le) hd0 hd1 hd hβ hr
  have hsep : ∀ m, @IsSeparable G.E Q _ _ S.toAlgebra (z m) :=
    (zeros_differenceSystem_finite_and_isSeparable β hS hFZ hj π hπ0 hπ1).2 _ hzz.1 hzz.2
  have hint : ∀ m, @IsIntegral G.E Q _ _ S.toAlgebra (z m) := fun m => (hsep m).isIntegral
  obtain ⟨hcl, hintL⟩ := isClosed_and_isIntegral_subfieldAdjoin S hS z hint
  have hTu : ∀ m, T (G.ψ (G.u m)) ∈ subfieldAdjoin S z := fun m => by
    rw [apply_coordinate_eq_add_scaledDifference (T := T) hSπ m]
    exact Subfield.add_mem _ (apply_mem_subfieldAdjoin S T π _)
      (Subfield.mul_mem _ (apply_mem_subfieldAdjoin S T π _) (Subfield.subset_closure (Or.inr ⟨m, rfl⟩)))
  have hTL : ∀ x, T x ∈ subfieldAdjoin S z := fun x =>
    mem_of_isClosed_of_norm_sub_le G.opb T S (fun x => (hT x).le) hd0 hd1 hd (subfieldAdjoin S z) hcl (apply_mem_subfieldAdjoin S T π) hTu x
  refine ⟨hTL, hcl, ?_⟩
  letI : NormedAlgebra G.E Q :=
    { norm_smul_le := fun r x => by
        rw [Algebra.smul_def, norm_mul]
        exact le_of_eq (by rw [RingHom.algebraMap_toAlgebra, hS]) }
  have hg : ∀ g : Q ≃ₐ[G.E] Q, (∀ m, ‖g (z m) - z m‖ < 1) → ∀ m, g (z m) = z m := by
    intro g hgz
    let σ : subfieldAdjoin S z →+* Q := (g : Q →+* Q).comp (subfieldAdjoin S z).subtype
    have hσ : ∀ y, ‖σ y‖ = ‖(y : Q)‖ := fun y =>
      norm_eq_of_minpoly_eq (K := G.E) (fun c => hS c) (fun c => hS c) (y : Q) (g y)
        (hintL y y.2) (minpoly.algEquiv_eq g (y : Q))
    have hσS : ∀ x, σ ⟨S x, apply_mem_subfieldAdjoin S T π x⟩ = S x := fun x => g.commutes x
    have hgS : ∀ x, g (S x) = S x := fun x => g.commutes x
    have hσT : ∀ m, σ ⟨T (G.ψ (G.u m)), hTL _⟩ = S (G.ψ (G.u m)) + S π * g (z m) := fun m => by
      show g (T (G.ψ (G.u m))) = _
      rw [apply_coordinate_eq_add_scaledDifference (T := T) hSπ m, map_add, map_mul, hgS, hgS]
    have key := hmin hTL σ hσ hσS (fun m => by
      rw [hσT, apply_coordinate_eq_add_scaledDifference (T := T) hSπ m]
      have e : S (G.ψ (G.u m)) + S π * g (z m) - (S (G.ψ (G.u m)) + S π * z m) =
        S π * (g (z m) - z m) := by ring
      rw [e, norm_mul, hS]
      calc ‖π‖ * ‖g (z m) - z m‖ < ‖π‖ * 1 := mul_lt_mul_of_pos_left (hgz m) hπ0
        _ = ‖π‖ := mul_one _)
    intro m
    have := key m
    rw [hσT, apply_coordinate_eq_add_scaledDifference (T := T) hSπ m] at this
    have h2 : S π * g (z m) = S π * z m := add_left_cancel this
    exact mul_left_cancel₀ hSπ h2
  have hFB' := hFB G.E Q j j (fun m => G.ψ (G.u m)) z G.opb (fun m => ⟨hsep m, hzz.1 m⟩) hg
  let e : IntermediateField.adjoin G.E (Set.range z) ≃+* subfieldAdjoin S z :=
    { toFun := fun y => ⟨y.1, y.2⟩
      invFun := fun y => ⟨y.1, y.2⟩
      left_inv := fun y => rfl
      right_inv := fun y => rfl
      map_mul' := fun x y => rfl
      map_add' := fun x y => rfl }
  have he : ∀ x, ‖e x‖ = ‖x‖ := fun x => rfl
  have h := isOrthonormalPBasis_map_isometry e he hFB'
  have hfun : (fun m => e (algebraMap G.E (IntermediateField.adjoin G.E (Set.range z)) (G.ψ (G.u m)))) =
      fun m => (⟨S (G.ψ (G.u m)), apply_mem_subfieldAdjoin S T π _⟩ : subfieldAdjoin S z) := by
    funext m
    apply Subtype.ext
    rfl
  rw [hfun] at h
  exact h

end

end Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents
