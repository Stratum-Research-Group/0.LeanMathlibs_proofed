import Desingularization.LogResolution.StableChartRefinement.JacobianDerivationsOfMonomialization
import Desingularization.LogResolution.StableChartRefinement.AdjoinTupleAlgHomExtension
import Desingularization.LogResolution.ThickLocalUniformization.ThickComap
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace PushedPoint
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

theorem isFull_of_derivation_det_ne_zero [Fact (ringExpChar Ω).Prime] [CharP Ω (ringExpChar Ω)] {F : IntermediateField k Ω} {ι : Type} [Fintype ι]
    [DecidableEq ι] (τ : ι → F) (hτ : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis (ringExpChar Ω) τ) (D : ι → Derivation k F Ω) (C : ℝ≥0)
    (hC : ∀ i (f : F), ‖D i f‖₊ ≤ C * ‖(f : Ω)‖₊) (hdet : (Matrix.of fun i j => D i (τ j)).det ≠ 0) : IsFull (normValuation Ω) F := by
  classical
  haveI : CharP F (ringExpChar Ω) := (RingHom.charP_iff_charP (algebraMap F Ω) _).2 inferInstance
  let e := Fintype.equivFin ι
  let δ : Fin (Fintype.card ι) → Ω → Ω := fun j x => if h : x ∈ F then D (e.symm j) ⟨x, h⟩ else 0
  have hδ : ∀ j (x : F), δ j x = D (e.symm j) x := fun j x => dif_pos x.2
  refine Desingularization.LogResolution.ThickLocalUniformization.thickComapOfBoundedDerivations (ringExpChar Ω) F Ω (normValuation Ω) _ (fun i => τ (e.symm i))
    (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.isPBasis_comp_equiv_symm (ringExpChar Ω) e hτ) ⊤ (fun f => ⟨f, trivial, 1, trivial, one_ne_zero, by simp⟩)
    (fun _ => trivial) (F.val : F →+* Ω) F.toSubring (fun f _ => f.2) δ C (fun j => ⟨fun x hx y hy => ?_, fun x hx y hy => ?_⟩)
    (fun j x hx => ?_) ?_
  · have := hδ j (⟨x, hx⟩ + ⟨y, hy⟩)
    rw [map_add, ← hδ, ← hδ] at this; exact this
  · have := hδ j (⟨x, hx⟩ * ⟨y, hy⟩)
    rw [Derivation.leibniz, ← hδ, ← hδ] at this; exact this
  · have := hC (e.symm j) ⟨x, hx⟩
    rw [← hδ] at this; exact this
  · have : (Matrix.of fun j i => δ j ((F.val : F →+* Ω) (τ (e.symm i)))) =
        (Matrix.of fun i j => D i (τ j)).submatrix e.symm e.symm := by
      ext j i; exact hδ j _
    rw [this, Matrix.det_submatrix_equiv_self]; exact hdet

theorem isFull_fieldRange_of_isGaussTuple [CompleteSpace Ω] [Desingularization.LogResolution.IsPerfectPrimeField k] [IsAlgClosed Ω] (hw : Henselization.IsTrivialOn k Ω (normValuation Ω)) (hE : HasLocalMonomialization κg (normValuation Ω) K)
    (Y : PushedValuation X) (m : ℕ) (b : Fin m → Ω) (r : Fin m → ℝ≥0) (hr : ∀ i, 0 < r i ∧ r i < 1)
    (hb : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ⊔ Y.Q.fieldRange).val b r)
    (Qb : adjoinTuple (adjoinTuple K ![Y.u]) b →ₐ[k] Ω) (hQ : ∀ (f : adjoinTuple K ![Y.u]) (f' : adjoinTuple (adjoinTuple K ![Y.u]) b), (f : Ω) = f' → Qb f' = Y.Q f)
    (hQb : ∀ i (f' : adjoinTuple (adjoinTuple K ![Y.u]) b), (f' : Ω) = b i → Qb f' = b i) : IsFull (normValuation Ω) Qb.fieldRange := by
  classical
  obtain ⟨_, _⟩ := LogNormalizer.ringExpChar_prime_and_charP k Ω
  obtain ⟨θ₀, hθ₀, hJacobianDerivs⟩ := DerivationExtension.jacobianDerivationsExist_of_hasLocalMonomialization hw hE X Y m b r hr hb Qb hQ hQb X.full
  have hE1 := (Desingularization.LogResolution.LocalUniformizationCharts.TrivialOnGroundField.expNegEpsProperties_of_isTrivialOn hw) κg K hE X.C₁ X.G₁
  obtain ⟨C'', hLE, hC''⟩ := hE1.2.2.2 X.full θ₀ hθ₀
  obtain ⟨D, hDb, hDdet⟩ := hJacobianDerivs C'' hLE hC''
  have hKE : K ≤ adjoinTuple (adjoinTuple K ![Y.u]) b := le_sup_left.trans le_sup_left
  have huK : Y.u ∈ adjoinTuple K ![Y.u] := le_sup_right (a := K) (subset_adjoin k _ ⟨0, rfl⟩)
  have hcE : ∀ j, (Fin.cons Y.u b : Fin (m + 1) → Ω) j ∈ adjoinTuple (adjoinTuple K ![Y.u]) b := fun j =>
    Fin.cases (by simpa using (le_sup_left : adjoinTuple K ![Y.u] ≤ adjoinTuple (adjoinTuple K ![Y.u]) b) huK)
      (fun i => by simpa using (le_sup_right : _ ≤ adjoinTuple (adjoinTuple K ![Y.u]) b) (subset_adjoin k _ ⟨i, rfl⟩)) j
  have hc : ∀ j, Qb ⟨_, hcE j⟩ = (Fin.cons Y.u b : Fin (m + 1) → Ω) j := fun j => by
    refine Fin.cases ?_ (fun i => ?_) j
    · rw [hQ ⟨Y.u, huK⟩ _ (by simp), Y.Q_u _ rfl]; simp
    · rw [hQb i _ (by simp)]; simp
  let z : X.C₁.CoordinateIndex ⊕ Fin (m + 1) → adjoinTuple (adjoinTuple K ![Y.u]) b :=
    Sum.elim (fun i => ⟨_, hKE (X.C₁.mem_of_mem_centerRing (X.C₁.coords_mem i))⟩) fun j => ⟨_, hcE j⟩
  let zn : X.C₁.CoordinateIndex ⊕ Fin (m + 1) → adjoinTuple (adjoinTuple K ![Y.u]) b :=
    Sum.elim (fun i => ⟨_, hKE (X.C₁.mem_of_mem_centerRing (LogNormalizer.logNormalizer_mem_centerRing X.C₁ i))⟩) fun j => ⟨_, hcE j⟩
  let τ : X.C₁.CoordinateIndex ⊕ Fin (m + 1) → Qb.fieldRange := fun i => ⟨Qb (z i), _, rfl⟩
  let ν : X.C₁.CoordinateIndex ⊕ Fin (m + 1) → Qb.fieldRange := fun i => ⟨Qb (zn i), _, rfl⟩
  have hpb := JacobianBound.isPBasis_fieldRange_of_isPBasis Qb (JacobianBound.isPBasis_coords_gaussVariable_append X Y b r hr hb z (by rintro (i | j) <;> rfl)) τ fun _ => rfl
  have hlow := hDdet τ ν (fun i f hf => congrArg Qb (Subtype.ext hf.symm)) (fun i f hf => congrArg Qb (Subtype.ext hf.symm))
    fun j => ⟨hc j, hc j⟩
  have hpos := hE1.2.2.1 X.full
  have hε : 0 < C''.infLogJacobianNorm := lt_of_le_of_lt bot_le hC''
  refine isFull_of_derivation_det_ne_zero τ hpb D (C''.infLogJacobianNorm ^ 2)⁻¹ (fun i f => ?_) fun h0 => ?_
  · rw [← div_eq_inv_mul, le_div_iff₀ (pow_pos hε 2)]; exact hDb i f
  · have e : (Matrix.of fun i j => D i (τ j) / (ν j : Ω)) =
        Matrix.of fun i j => (ν j : Ω)⁻¹ * (Matrix.of fun i j => D i (τ j)) i j := by
      ext i j; simp [div_eq_inv_mul]
    rw [e, Matrix.det_mul_row, h0, mul_zero, nnnorm_zero] at hlow
    exact absurd hlow (not_le.2 hpos)

theorem isGaussTuple_empty (L : IntermediateField k Ω) : IsGaussTuple (normValuation Ω) L.val (Fin.elim0 : Fin 0 → Ω) Fin.elim0 :=
  ⟨fun i => i.elim0, fun P d => by
    obtain rfl : d = 0 := Subsingleton.elim _ _
    rw [MvPolynomial.eq_C_of_isEmpty P]; simp⟩

omit [IsUltrametricDist Ω] in
theorem exists_ext_adjoinTuple_empty {E : IntermediateField k Ω} (Q : E →ₐ[k] Ω) :
    ∃ Qb : adjoinTuple E (Fin.elim0 : Fin 0 → Ω) →ₐ[k] Ω, (∀ (f : E) (f' : adjoinTuple E (Fin.elim0 : Fin 0 → Ω)), (f : Ω) = f' → Qb f' = Q f) ∧
      Qb.fieldRange = Q.fieldRange := by
  have he : adjoinTuple E (Fin.elim0 : Fin 0 → Ω) ≤ E :=
    sup_le le_rfl (adjoin_le_iff.2 (by rintro _ ⟨i, -⟩; exact i.elim0))
  have hQ : ∀ (f : E) (f' : adjoinTuple E (Fin.elim0 : Fin 0 → Ω)), (f : Ω) = f' → Q.comp (inclusion he) f' = Q f :=
    fun f f' h => congrArg Q (Subtype.ext h.symm)
  refine ⟨Q.comp (inclusion he), hQ, ?_⟩
  ext x; constructor
  · rintro ⟨f, rfl⟩; exact ⟨_, rfl⟩
  · rintro ⟨f, rfl⟩; exact ⟨⟨f, (le_sup_left : E ≤ _) f.2⟩, hQ f _ rfl⟩

theorem isFull_fieldRange_embedding [CompleteSpace Ω] [Desingularization.LogResolution.IsPerfectPrimeField k] [IsAlgClosed Ω] (hw : Henselization.IsTrivialOn k Ω (normValuation Ω)) (hE : HasLocalMonomialization κg (normValuation Ω) K)
    (Y : PushedValuation X) : IsFull (normValuation Ω) Y.Q.fieldRange := by
  obtain ⟨Qb, hQ, e⟩ := exists_ext_adjoinTuple_empty Y.Q
  rw [← e]
  exact isFull_fieldRange_of_isGaussTuple hw hE Y 0 Fin.elim0 Fin.elim0 (fun i => i.elim0) (isGaussTuple_empty _) Qb hQ (fun i => i.elim0)

end PushedPoint
end Desingularization.LogResolution.PushedBall
