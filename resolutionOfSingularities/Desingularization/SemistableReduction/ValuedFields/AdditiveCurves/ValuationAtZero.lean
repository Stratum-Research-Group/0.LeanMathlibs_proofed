import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.RelationComap
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DerivationExpansions

section
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames
variable {p j : ℕ} [Fact p.Prime] {P : Type u} [NormedField P] [IsUltrametricDist P] [CharP P p]
  [PerfectRing P p] {G : GlobalFrame p j P} (β : Fin j → G.O)
  {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q] [IsAlgClosed Q]

noncomputable def valuationAtZero (S T : G.E →+* Q) (π : G.E) : Fin j → Q :=
  fun m => (T (G.ψ (G.u m)) - S (G.ψ (G.u m))) / S π

lemma mem_adjoin_set (S T : G.E →+* Q) (π : G.E) (x : G.E) : S x ∈ adjoin S (valuationAtZero S T π) :=
  Subfield.subset_closure (Or.inl ⟨x, rfl⟩)

lemma translate_unit_eq {S T : G.E →+* Q} {π : G.E} (hSπ : S π ≠ 0) (m : Fin j) :
    T (G.ψ (G.u m)) = S (G.ψ (G.u m)) + S π * valuationAtZero S T π m := by
  simp only [valuationAtZero]; field_simp; ring

lemma exists_basis_extension (hFB : firstBreak.{u} p) (hFZ : FiniteZeros.{u})
    (hj : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant (jacobian fun m => (β m : MvPowerSeries (Fin j) P)))
    {S T : G.E →+* Q} (hS : ∀ x, ‖S x‖ = ‖x‖) (hT : ∀ x, ‖T x‖ = ‖x‖) {d : ℝ} (hd0 : 0 ≤ d)
    (hd1 : d < 1) (hd : ∀ x, ‖T x - S x‖ ≤ d * ‖x‖) (hβ : ∀ i, T (G.ψ (β i)) = S (G.ψ (β i)))
    (π : G.E) (hπ0 : 0 < ‖π‖) (hπ1 : ‖π‖ < 1)
    (hr : ∀ m, ‖T (G.ψ (G.u m)) - S (G.ψ (G.u m))‖ ≤ ‖π‖)
    (hmin : ∀ (hTL : ∀ x, T x ∈ adjoin S (valuationAtZero S T π)) (σ : adjoin S (valuationAtZero S T π) →+* Q),
      (∀ y, ‖σ y‖ = ‖(y : Q)‖) → (∀ x, σ ⟨S x, mem_adjoin_set S T π x⟩ = S x) →
      (∀ m, ‖σ ⟨T (G.ψ (G.u m)), hTL _⟩ - T (G.ψ (G.u m))‖ < ‖π‖) →
      ∀ m, σ ⟨T (G.ψ (G.u m)), hTL _⟩ = T (G.ψ (G.u m))) :
    ∃ hTL : ∀ x, T x ∈ adjoin S (valuationAtZero S T π), IsClosed (adjoin S (valuationAtZero S T π) : Set Q) ∧
      IsOrthogonalBasis p fun m => (⟨S (G.ψ (G.u m)), mem_adjoin_set S T π _⟩ : adjoin S (valuationAtZero S T π)) := by
  have := charP_residueField G
  have hSπ : S π ≠ 0 := by rw [← norm_pos_iff, hS]; exact hπ0
  letI nnf : NontriviallyNormedField G.E :=
    NontriviallyNormedField.ofNormNeOne ⟨π, norm_pos_iff.mp hπ0, hπ1.ne⟩
  letI : Algebra G.E Q := S.toAlgebra
  set z := valuationAtZero S T π with hz
  have hzz := point_zero β hS π hπ0 T (fun x => (hT x).le) hd0 hd1 hd hβ hr
  have hsep : ∀ m, @IsSeparable G.E Q _ _ S.toAlgebra (z m) :=
    (finite_of_separable β hS hFZ hj π hπ0 hπ1).2 _ hzz.1 hzz.2
  have hint : ∀ m, @_root_.IsIntegral G.E Q _ _ S.toAlgebra (z m) := fun m => (hsep m).isIntegral
  obtain ⟨hcl, hintL⟩ := adjoin_integrallyClosed S hS z hint
  have hTu : ∀ m, T (G.ψ (G.u m)) ∈ adjoin S z := fun m => by
    rw [translate_unit_eq (T := T) hSπ m]
    exact Subfield.add_mem _ (mem_adjoin_set S T π _)
      (Subfield.mul_mem _ (mem_adjoin_set S T π _) (Subfield.subset_closure (Or.inr ⟨m, rfl⟩)))
  have hTL : ∀ x, T x ∈ adjoin S z := fun x =>
    mem_of_close G.opb T S (fun x => (hT x).le) hd0 hd1 hd (adjoin S z) hcl (mem_adjoin_set S T π) hTu x
  refine ⟨hTL, hcl, ?_⟩
  letI : NormedAlgebra G.E Q :=
    { norm_smul_le := fun r x => by
        rw [Algebra.smul_def, norm_mul]; exact le_of_eq (by rw [RingHom.algebraMap_toAlgebra, hS]) }
  have hg : ∀ g : Q ≃ₐ[G.E] Q, (∀ m, ‖g (z m) - z m‖ < 1) → ∀ m, g (z m) = z m := by
    intro g hgz
    let σ : adjoin S z →+* Q := (g : Q →+* Q).comp (adjoin S z).subtype
    have hσ : ∀ y, ‖σ y‖ = ‖(y : Q)‖ := fun y =>
      norm_eq_of_minpoly (K := G.E) (fun c => hS c) (fun c => hS c) (y : Q) (g y)
        (hintL y y.2) (minpoly.algEquiv_eq g (y : Q))
    have hσS : ∀ x, σ ⟨S x, mem_adjoin_set S T π x⟩ = S x := fun x => g.commutes x
    have hgS : ∀ x, g (S x) = S x := fun x => g.commutes x
    have hσT : ∀ m, σ ⟨T (G.ψ (G.u m)), hTL _⟩ = S (G.ψ (G.u m)) + S π * g (z m) := fun m => by
      show g (T (G.ψ (G.u m))) = _
      rw [translate_unit_eq (T := T) hSπ m, map_add, map_mul, hgS, hgS]
    have key := hmin hTL σ hσ hσS (fun m => by
      rw [hσT, translate_unit_eq (T := T) hSπ m]
      have e : S (G.ψ (G.u m)) + S π * g (z m) - (S (G.ψ (G.u m)) + S π * z m) =
        S π * (g (z m) - z m) := by ring
      rw [e, norm_mul, hS]
      calc ‖π‖ * ‖g (z m) - z m‖ < ‖π‖ * 1 := mul_lt_mul_of_pos_left (hgz m) hπ0
        _ = ‖π‖ := mul_one _)
    intro m
    have := key m
    rw [hσT, translate_unit_eq (T := T) hSπ m] at this
    have h2 : S π * g (z m) = S π * z m := add_left_cancel this
    exact mul_left_cancel₀ hSπ h2
  have hFB' := hFB G.E Q j j (fun m => G.ψ (G.u m)) z G.opb (fun m => ⟨hsep m, hzz.1 m⟩) hg
  let e : IntermediateField.adjoin G.E (Set.range z) ≃+* adjoin S z :=
    { toFun := fun y => ⟨y.1, y.2⟩
      invFun := fun y => ⟨y.1, y.2⟩
      left_inv := fun y => rfl
      right_inv := fun y => rfl
      map_mul' := fun x y => rfl
      map_add' := fun x y => rfl }
  have he : ∀ x, ‖e x‖ = ‖x‖ := fun x => rfl
  have h := orthogonalBasis_map e he hFB'
  have hfun : (fun m => e (algebraMap G.E (IntermediateField.adjoin G.E (Set.range z)) (G.ψ (G.u m)))) =
      fun m => (⟨S (G.ψ (G.u m)), mem_adjoin_set S T π _⟩ : adjoin S z) := by
    funext m; apply Subtype.ext; rfl
  rw [hfun] at h
  exact h

end

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DerivationExpansions
