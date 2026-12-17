import Foliation.AllRanks.Local.Splitting.StrictValuationLift
import Foliation.AllRanks.Local.SplittingOperator.SylvesterOperatorProperties

universe u

namespace Foliation.AllRanks.Local.Splitting

open Curves.Local.Derivations Curves.Local.ThickTowers GoodLocus Splitting Matrix

section Ult

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def DerivationsBasisAdjointValueGt (D : Derivation k Ω Ω) (s : ℝ) : Prop :=
  ∃ (n : ℕ) (θ : Fin n → Derivation k Ω Ω) (C : Matrix (Fin n) (Fin n) Ω), LinearIndependent Ω θ ∧
    Curves.Local.Derivations.boundedDerivations k Ω ≤ Submodule.span Ω (Set.range θ) ∧ (∀ e, ⁅D, θ e⁆ = ∑ f, C e f • θ f) ∧
    EntriesValueGt C ((s : ℝ) : EReal)

theorem finset_sum_derivation_apply {ι : Type*} (s : Finset ι) (f : ι → Derivation k Ω Ω) (a : Ω) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  show (Derivation.coeFnAddMonoidHom (∑ i ∈ s, f i)) a = _
  rw [map_sum, Finset.sum_apply]; rfl

theorem brk_smul_right (A : AlgebroidData k Ω) (X Y : Fin A.ρ → Ω) (c : Ω) :
    A.bracket X (c • Y) = A.anchor X c • Y + c • A.bracket X Y := by
  funext m
  simp only [AlgebroidData.bracket, Pi.smul_apply, smul_eq_mul, Pi.add_apply, hat_smul, Derivation.smul_apply,
    Derivation.leibniz]
  have h1 : ∑ a, ∑ b, X a * (c * Y b) * A.structConst a b m = c * ∑ a, ∑ b, X a * Y b * A.structConst a b m := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
  rw [h1]
  ring

theorem lie_sum_smul_of_structureMatrix (D : Derivation k Ω Ω) {n : ℕ} (θ : Fin n → Derivation k Ω Ω)
    (C : Matrix (Fin n) (Fin n) Ω) (hC : ∀ e, ⁅D, θ e⁆ = ∑ f, C e f • θ f) (a : Fin n → Ω) :
    ⁅D, ∑ e, a e • θ e⁆ = ∑ f, (D (a f) + ∑ e, a e * C e f) • θ f := by
  ext h
  have hCh : ∀ e, D (θ e h) - θ e (D h) = ∑ f, C e f * θ f h := fun e => by
    have := congrArg (fun E : Derivation k Ω Ω => E h) (hC e)
    simp only [Derivation.commutator_apply, finset_sum_derivation_apply, Derivation.smul_apply, smul_eq_mul] at this
    exact this
  simp only [Derivation.commutator_apply, finset_sum_derivation_apply, Derivation.smul_apply, smul_eq_mul, map_sum,
    Derivation.leibniz, _root_.add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  have e2 : ∑ x, ∑ i, a i * C i x * θ x h = ∑ i, a i * (D (θ i h) - θ i (D h)) := by
    simp only [hCh, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun e _ => by ring
  rw [e2]
  simp only [_root_.mul_sub, Finset.sum_sub_distrib]
  have : ∑ e, θ e h * D (a e) = ∑ e, D (a e) * θ e h := Finset.sum_congr rfl fun e _ => mul_comm _ _
  rw [this]
  ring

end Ult

section Main

variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]

theorem adjointBasisValueGt_of_derivationsBasisAdjointValueGt (K : IntermediateField k Ω) (F : MonomialFrame K) (h6 : LatticeInterSubspaceSummand Ω) (h7 : ConnMatrixValueGtOfLattice k Ω)
    (hL8 : Statement.DerivationOrderStrict K F)
    (hS6 : IsStandardFramedSetup K F → ∀ (D : Derivation k Ω Ω) (s : ℝ), Statement.IsAdmissibleLevel F D s → DerivationsBasisAdjointValueGt D s) :
    AdjointActionSmallBasis K F := by
  classical
  intro hStd A hA N hF hN X s hsee
  haveI : IsUltrametricDist Ω := hStd.1.2.1
  haveI : IsAlgClosed Ω := hStd.1.2.2.isAlgClosed
  haveI : CharZero k := hStd.1.1
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  set D := A.anchor X with hDdef

  have hstrict : ∀ h : Ω, h ≠ 0 → ‖D h‖ < Real.exp (-s) * ‖h‖ := by
    intro h h0
    have h1 := (SplittingOperator.norm_scaledDerivation_bounds hStd hL8 hsee).2 h h0
    simp only [SplittingOperator.scaledDerivation, norm_mul] at h1
    rw [SplittingOperator.norm_xpow hStd.2 (Submodule.neg_mem _ hsee.2.1), neg_neg] at h1
    have hp := Real.exp_pos s
    have : ‖D h‖ < ‖h‖ / Real.exp s := by rw [lt_div_iff₀ hp, mul_comm]; exact h1
    rwa [div_eq_mul_inv, ← Real.exp_neg, mul_comm] at this

  have hbig : ∀ r : ℝ, ∃ lam : Ω, r < ‖lam‖ := by
    obtain ⟨a, -, ha0, ha1⟩ := hStd.1.2.2.exists_norm_ne_one
    obtain ⟨b, hb⟩ : ∃ b : Ω, 1 < ‖b‖ := by
      rcases lt_or_gt_of_ne ha1 with h | h
      · refine ⟨a⁻¹, ?_⟩
        rw [norm_inv]
        exact one_lt_inv₀ (norm_pos_iff.2 ha0) |>.2 h
      · exact ⟨a, h⟩
    intro r
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt r hb
    exact ⟨b ^ n, by rw [norm_pow]; exact hn⟩

  obtain ⟨n0, Y', hY'li, hY'span, hY'ad⟩ := exists_isotropy_basis_brk_eq_zero hA N hF hN X

  obtain ⟨n, θ, C, hli, hDDle, hC, hCgt⟩ := hS6 hStd D s hsee

  have hatmem : ∀ Y : Fin A.ρ → Ω, A.anchor Y ∈ Submodule.span Ω (Set.range θ) := fun Y =>
    hDDle (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hA.basisAnchor_mem j))
  let bθ := Module.Basis.span hli
  let hatL : (Fin A.ρ → Ω) →ₗ[Ω] Submodule.span Ω (Set.range θ) :=
    { toFun := fun Y => ⟨A.anchor Y, hatmem Y⟩
      map_add' := fun Y Z => Subtype.ext (hat_add A Y Z)
      map_smul' := fun c Y => Subtype.ext (hat_smul A c Y) }
  let coefL : (Fin A.ρ → Ω) →ₗ[Ω] (Fin n → Ω) := bθ.equivFun.toLinearMap ∘ₗ hatL
  have hexp : ∀ Y, A.anchor Y = ∑ e, coefL Y e • θ e := fun Y => by
    have := congrArg Subtype.val (bθ.sum_equivFun (hatL Y))
    simp only [Submodule.coe_sum, Submodule.coe_smul, bθ, Module.Basis.span_apply] at this
    exact this.symm
  have huniq : ∀ a a' : Fin n → Ω, ∑ e, a e • θ e = ∑ e, a' e • θ e → a = a' := fun a a' h => by
    have := Fintype.linearIndependent_iff.mp hli (a - a') (by
      simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, h, sub_self])
    funext e; exact sub_eq_zero.mp (this e)
  have hcoef_brk : ∀ Y, coefL (A.bracket X Y) = fun f => D (coefL Y f) + ∑ e, coefL Y e * C e f := fun Y => by
    apply huniq
    rw [← hexp, TerminalCase.hat_brk_eq_lie_hat hA, hexp Y, lie_sum_smul_of_structureMatrix D θ C hC]

  set M := ∑ e, ∑ i, ‖θ e (A.boundaryCoeffApply X i)‖ + 1 with hM
  have hMpos : 0 < M := by
    have : 0 ≤ ∑ e, ∑ i, ‖θ e (A.boundaryCoeffApply X i)‖ :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  obtain ⟨lam, hlam⟩ := hbig (M / Real.exp (-s))
  have hlampos : 0 < ‖lam‖ := lt_trans (div_pos hMpos (Real.exp_pos _)) hlam
  set μ := lam⁻¹ with hμ
  have hμ0 : μ ≠ 0 := inv_ne_zero (norm_pos_iff.1 hlampos)
  have hμsmall : ‖μ‖ * M < Real.exp (-s) := by
    rw [hμ, norm_inv, inv_mul_lt_iff₀ hlampos]
    rw [div_lt_iff₀ (Real.exp_pos _)] at hlam
    linarith [mul_comm (Real.exp (-s)) ‖lam‖]
  have hθab : ∀ e i, ‖μ * θ e (A.boundaryCoeffApply X i)‖ < Real.exp (-s) := fun e i => by
    rw [norm_mul]
    have hle : ‖θ e (A.boundaryCoeffApply X i)‖ ≤ M := by
      have h1 : ‖θ e (A.boundaryCoeffApply X i)‖ ≤ ∑ i', ‖θ e (A.boundaryCoeffApply X i')‖ :=
        Finset.single_le_sum (f := fun i' => ‖θ e (A.boundaryCoeffApply X i')‖) (fun _ _ => norm_nonneg _)
          (Finset.mem_univ i)
      have h2 : ∑ i', ‖θ e (A.boundaryCoeffApply X i')‖ ≤ ∑ e', ∑ i', ‖θ e' (A.boundaryCoeffApply X i')‖ :=
        Finset.single_le_sum (f := fun e' => ∑ i', ‖θ e' (A.boundaryCoeffApply X i')‖)
          (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ e)
      linarith
    calc ‖μ‖ * ‖θ e (A.boundaryCoeffApply X i)‖ ≤ ‖μ‖ * M := mul_le_mul_of_nonneg_left hle (norm_nonneg _)
      _ < Real.exp (-s) := hμsmall
  have hdμ : ‖D μ / μ‖ < Real.exp (-s) := by
    rw [norm_div, div_lt_iff₀ (norm_pos_iff.2 hμ0)]
    exact hstrict μ hμ0

  let abarL : Fin A.numBoundary → (Fin A.ρ → Ω) →ₗ[Ω] Ω := fun i =>
    { toFun := fun Y => A.boundaryCoeffApply Y i
      map_add' := fun Y Z => boundaryCoeffApply_add A Y Z i
      map_smul' := fun c Y => boundaryCoeffApply_smul A c Y i }
  let π : (Fin A.ρ → Ω) →ₗ[Ω] (Fin (n + A.numBoundary) → Ω) :=
    LinearMap.pi fun r => Fin.addCases (motive := fun _ => (Fin A.ρ → Ω) →ₗ[Ω] Ω)
      (fun e => (LinearMap.proj e) ∘ₗ coefL) (fun i => μ • abarL i) r
  have hπl : ∀ Y (e : Fin n), π Y (Fin.castAdd A.numBoundary e) = coefL Y e := fun Y e => by
    simp [π]
  have hπr : ∀ Y (i : Fin A.numBoundary), π Y (Fin.natAdd n i) = μ * A.boundaryCoeffApply Y i := fun Y i => by
    simp [π, abarL]
  let Bw : Matrix (Fin (n + A.numBoundary)) (Fin (n + A.numBoundary)) Ω := Matrix.of fun r r' =>
    Fin.addCases (motive := fun _ => Ω)
      (fun e => Fin.addCases (motive := fun _ => Ω) (fun f => C e f) (fun i => -(μ * θ e (A.boundaryCoeffApply X i))) r')
      (fun i => Fin.addCases (motive := fun _ => Ω) (fun _ => 0)
        (fun i' => if i = i' then -(D μ / μ) else 0) r') r
  have hBw : EntriesValueGt Bw ((s : ℝ) : EReal) := by
    apply mgt_of_norm_lt
    intro r r'
    refine Fin.addCases (fun e => ?_) (fun i => ?_) r <;>
      refine Fin.addCases (fun f => ?_) (fun i' => ?_) r'
    · simpa [Bw] using norm_lt_of_mgt hCgt e f
    · simpa [Bw, norm_neg] using hθab e i'
    · simp [Bw, Real.exp_pos]
    · simp only [Bw, Matrix.of_apply, Fin.addCases_right]
      split_ifs
      · rw [norm_neg]; exact hdμ
      · simp [Real.exp_pos]
  have hπ : ∀ Y, π (A.bracket X Y) = nablaVec D Bw (π Y) := by
    intro Y
    funext r
    simp only [nablaVec, Pi.add_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_add]
    refine Fin.addCases (fun f => ?_) (fun i => ?_) r
    · simp only [hπl, hπr, hcoef_brk, Bw, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right,
        MulZeroClass.mul_zero, Finset.sum_const_zero, add_zero]
    · simp only [hπl, hπr, Bw, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right,
        boundaryCoeffApply_brk A hA, hexp Y, finset_sum_derivation_apply, Derivation.smul_apply, smul_eq_mul, mul_ite, MulZeroClass.mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, if_true, Derivation.leibniz]
      rw [_root_.mul_sub, Finset.mul_sum]
      have : ∀ e, μ * (coefL Y e * θ e (A.boundaryCoeffApply X i)) = -(coefL Y e * -(μ * θ e (A.boundaryCoeffApply X i))) :=
        fun e => by ring
      simp only [this, Finset.sum_neg_distrib]
      field_simp
      ring
  have hker : LinearMap.ker π = Submodule.span Ω (Set.range Y') := by
    rw [hY'span]
    ext Y
    rw [LinearMap.mem_ker, mem_isotropySubmodule]
    constructor
    · intro h
      have hc : ∀ e, coefL Y e = 0 := fun e => by rw [← hπl, h]; rfl
      refine ⟨?_, fun i => ?_⟩
      · rw [hexp Y]; simp [hc]
      · have := congrFun h (Fin.natAdd n i)
        rw [hπr] at this
        exact (mul_eq_zero.mp this).resolve_left hμ0
    · rintro ⟨h1, h2⟩
      have hc : coefL Y = 0 := by
        have : hatL Y = 0 := Subtype.ext h1
        simp only [coefL, LinearMap.comp_apply, this, _root_.map_zero]
      funext r
      refine Fin.addCases (fun e => ?_) (fun i => ?_) r
      · rw [hπl, hc]; rfl
      · rw [hπr, h2, MulZeroClass.mul_zero]; rfl
  exact exists_basis_adjoint_matrix_mgt D s h6 h7 hstrict hbig (A.bracket X) (fun c Y => brk_smul_right A X Y c) π Bw hBw hπ Y'
    hY'li hker (fun i => by simpa using hY'ad i)

end Main

end Foliation.AllRanks.Local.Splitting
