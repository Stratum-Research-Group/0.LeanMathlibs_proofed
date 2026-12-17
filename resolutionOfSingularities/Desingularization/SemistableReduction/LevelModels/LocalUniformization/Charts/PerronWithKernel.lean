import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.ChartStandardPresentationProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.CenterSubalgebra
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Valuations.ValuedFieldPropositions
open scoped NNReal

universe u

namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.ValueMapKernels
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

variable {ι : Type} [Fintype ι]

noncomputable def valueMap (g : ι → ℝ) : (ι → ℤ) →ₗ[ℤ] ℝ :=
  ∑ i, (LinearMap.proj i : (ι → ℤ) →ₗ[ℤ] ℤ).smulRight (g i)

theorem valueMap_apply (g : ι → ℝ) (a : ι → ℤ) : valueMap g a = ∑ i, (a i : ℝ) * g i := by
  simp [valueMap, zsmul_eq_mul]

theorem sum_basis_equivFun_mul_coe {Q : Submodule ℤ ℝ} {n : ℕ} (β : Module.Basis (Fin n) ℤ Q) (q : Q) :
    ∑ j, (β.equivFun q j : ℝ) * (β j : ℝ) = (q : ℝ) := by
  calc ∑ j, (β.equivFun q j : ℝ) * (β j : ℝ) = ((∑ j, β.equivFun q j • β j : Q) : ℝ) := by
        rw [Submodule.coe_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Submodule.coe_smul, zsmul_eq_mul]
    _ = q := by rw [β.sum_equivFun]

end Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.ValueMapKernels

namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.ValueMapKernels

theorem perronWithKernel_of_existsPositiveBasis (h : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ExistsPositiveBasis) : PerronWithKernel := by
  intro m g S hS
  classical
  let φ := valueMap g
  let Q := LinearMap.range φ
  have : Module.Finite ℤ Q := inferInstance
  have : Module.Free ℤ Q := inferInstance
  let βQ := Module.finBasis ℤ Q
  let φ' : (Fin m → ℤ) →ₗ[ℤ] Q := φ.rangeRestrict
  have hφ' : ∀ a, (φ' a : ℝ) = valueMap g a := fun a => rfl
  obtain ⟨sec, hsec⟩ := Module.projective_lifting_property φ' (LinearMap.id)
    (LinearMap.surjective_rangeRestrict φ)
  have hsec' : ∀ q, φ' (sec q) = q := fun q => LinearMap.congr_fun hsec q
  obtain ⟨c, κ⟩ := Submodule.basisOfPid (Pi.basisFun ℤ (Fin m)) (LinearMap.ker φ)
  let h0 : Fin (Module.finrank ℤ Q) → ℝ := fun j => (βQ j : ℝ)
  have hli0 : LinearIndependent ℤ h0 :=
    βQ.linearIndependent.map' Q.subtype (Submodule.ker_subtype Q)
  obtain ⟨b', hpos', hcoord'⟩ := h _ h0 hli0 (S.image fun a => βQ.equivFun (φ' a)) (by
    intro c hc
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hc
    rw [sum_basis_equivFun_mul_coe βQ (φ' a), hφ', valueMap_apply]
    exact hS a ha)
  let β' : Module.Basis (Fin (Module.finrank ℤ Q)) ℤ Q := b'.map βQ.equivFun.symm
  have hβ'v : ∀ j, (β' j : ℝ) = ∑ i, (b' j i : ℝ) * h0 i := by
    intro j
    have hb : βQ.equivFun (β' j) = b' j := by
      show βQ.equivFun (βQ.equivFun.symm (b' j)) = b' j
      exact LinearEquiv.apply_symm_apply _ _
    rw [← sum_basis_equivFun_mul_coe βQ (β' j), hb]
  have hβ'r : ∀ q j, β'.repr q j = b'.repr (βQ.equivFun q) j := fun q j => rfl
  let f : (Q × LinearMap.ker φ) →ₗ[ℤ] (Fin m → ℤ) := sec.coprod (LinearMap.ker φ).subtype
  have hker : ∀ a, a - sec (φ' a) ∈ LinearMap.ker φ := by
    intro a
    rw [LinearMap.mem_ker, map_sub]
    have := congrArg Subtype.val (hsec' (φ' a))
    rw [hφ', hφ'] at this
    rw [sub_eq_zero]
    exact this.symm
  let g' : (Fin m → ℤ) →ₗ[ℤ] (Q × LinearMap.ker φ) :=
    φ'.prod (LinearMap.codRestrict (LinearMap.ker φ) (LinearMap.id - sec ∘ₗ φ') hker)
  have hφk : ∀ x : LinearMap.ker φ, φ' x = 0 := fun x => Subtype.ext (by
    rw [hφ']; exact x.2)
  let E : (Q × LinearMap.ker φ) ≃ₗ[ℤ] (Fin m → ℤ) := LinearEquiv.ofLinear f g'
    (by ext a : 1; simp [f, g'])
    (by
      apply LinearMap.ext
      rintro ⟨q, x⟩
      apply Prod.ext
      · simp [f, g', hsec', hφk]
      · apply Subtype.ext
        simp [f, g', hsec', hφk])
  let B := (β'.prod κ).map E
  have hBl : ∀ j, B (Sum.inl j) = sec (β' j) := fun j => by simp [B, E, f]
  have hBr : ∀ l, B (Sum.inr l) = (κ l : Fin m → ℤ) := fun l => by simp [B, E, f]
  have hBrepr : ∀ a j, B.repr a (Sum.inl j) = β'.repr (φ' a) j := fun a j => by simp [B, E, g']
  have hvl : ∀ j, ∑ i, (B (.inl j) i : ℝ) * g i = (β' j : ℝ) := fun j => by
    rw [← valueMap_apply, hBl, ← hφ', hsec']
  refine ⟨Module.finrank ℤ Q, c, B, ?_, ?_, ?_, ?_, ?_⟩
  · have := Module.finrank_eq_card_basis B
    simp at this
    omega
  · have : (fun j => ∑ i, (B (.inl j) i : ℝ) * g i) = Q.subtype ∘ β' := funext fun j => hvl j
    rw [this]
    exact β'.linearIndependent.map' Q.subtype (Submodule.ker_subtype Q)
  · intro j
    rw [hvl, hβ'v]
    exact hpos' j
  · intro l
    rw [← valueMap_apply, hBr]
    exact (κ l).2
  · intro a ha j
    rw [hBrepr, hβ'r]
    exact hcoord' _ (Finset.mem_image_of_mem _ ha) j

namespace ValueMapKernels

variable {ι : Type} [Fintype ι]

theorem laurentMonomial_sum {κ : Type} {Ω : Type u} [Field Ω] {u : ι → Ω} (hu : ∀ i, u i ≠ 0) (s : Finset κ)
    (A : κ → ι → ℤ) : laurentMonomial u (∑ j ∈ s, A j) = ∏ j ∈ s, laurentMonomial u (A j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [laurentMonomial_zero]
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, laurentMonomial_add hu, ih]

end ValueMapKernels

namespace ValueMapKernels

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem exists_pow_valuation_eq (hw : HenselianValuations.IsAdmissibleBase k Ω w) {γ : k} (hγ : γ ≠ 0) {N : ℕ} (hN : 0 < N) :
    ∃ δ : k, δ ≠ 0 ∧ w (algebraMap k Ω δ) ^ N = w (algebraMap k Ω γ) := by
  rcases hw with h | h
  · exact ⟨1, one_ne_zero, by rw [map_one, map_one, one_pow, h γ hγ]⟩
  · haveI : IsAlgClosed k := h.1
    obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_pow_nat_eq γ hN
    refine ⟨δ, ?_, by rw [← map_pow, ← map_pow, hδ]⟩
    rintro rfl
    rw [zero_pow hN.ne'] at hδ
    exact hγ hδ.symm

end ValueMapKernels

theorem perronMultiplicative_of_isAdmissibleBase {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    (_h : PerronWithKernel) (hw : HenselianValuations.IsAdmissibleBase k Ω w) : PerronMultiplicative k Ω w := by
  intro ι _ u hu
  classical
  let Kr : Submodule ℤ (ι → ℤ) :=
    { carrier := {a | ∃ γ : k, γ ≠ 0 ∧ w (laurentMonomial u a) = w (algebraMap k Ω γ)}
      add_mem' := by
        rintro a b ⟨γ, hγ, ha⟩ ⟨δ, hδ, hb⟩
        exact ⟨γ * δ, mul_ne_zero hγ hδ, by rw [laurentMonomial_add hu, map_mul, ha, hb, map_mul, map_mul]⟩
      zero_mem' := ⟨1, one_ne_zero, by rw [laurentMonomial_zero, map_one, map_one, map_one]⟩
      smul_mem' := by
        rintro n a ⟨γ, hγ, ha⟩
        exact ⟨γ ^ n, zpow_ne_zero n hγ, by rw [laurentMonomial_zsmul, map_zpow₀, ha, map_zpow₀, map_zpow₀]⟩ }
  have hsat : ∀ (n : ℤ) (a : ι → ℤ), n ≠ 0 → n • a ∈ Kr → a ∈ Kr := by
    rintro n a hn ⟨γ, hγ, ha⟩
    rw [laurentMonomial_zsmul, map_zpow₀] at ha
    have hN : 0 < n.natAbs ^ 2 := pow_pos (Int.natAbs_pos.2 hn) 2
    obtain ⟨δ, hδ, hδγ⟩ := exists_pow_valuation_eq hw (zpow_ne_zero n hγ) hN
    refine ⟨δ, hδ, ?_⟩
    have hsq : ((n.natAbs ^ 2 : ℕ) : ℤ) = n * n := by push_cast; rw [sq_abs, sq]
    have h1 : w (laurentMonomial u a) ^ (n.natAbs ^ 2) = w (algebraMap k Ω δ) ^ (n.natAbs ^ 2) := by
      rw [hδγ, map_zpow₀, ← zpow_natCast, hsq, zpow_mul, ha, map_zpow₀]
    exact (pow_left_inj₀ zero_le zero_le hN.ne').1 h1
  have : Module.IsTorsionFree ℤ ((ι → ℤ) ⧸ Kr) := Module.IsTorsionFree.of_smul_eq_zero fun n q hq => by
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective Kr q
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hq
    by_cases hn : n = 0
    · exact Or.inl hn
    · exact Or.inr ((Submodule.Quotient.mk_eq_zero Kr).2 (hsat n a hn hq))
  let βQ := Module.finBasis ℤ ((ι → ℤ) ⧸ Kr)
  obtain ⟨sec, hsec⟩ := Module.projective_lifting_property Kr.mkQ LinearMap.id (Submodule.mkQ_surjective Kr)
  have hsec' : ∀ q, Kr.mkQ (sec q) = q := fun q => LinearMap.congr_fun hsec q
  have hsec'' : ∀ q, (Submodule.Quotient.mk (sec q) : (ι → ℤ) ⧸ Kr) = q := hsec'
  obtain ⟨c, κ⟩ := Submodule.basisOfPid (Pi.basisFun ℤ ι) Kr
  have hker : ∀ a, a - sec (Kr.mkQ a) ∈ Kr := fun a => by
    have h0 : Kr.mkQ (a - sec (Kr.mkQ a)) = 0 := by rw [map_sub, hsec', sub_self]
    exact (Submodule.Quotient.mk_eq_zero Kr).1 h0
  have hφk : ∀ x : Kr, (Submodule.Quotient.mk (x : ι → ℤ) : (ι → ℤ) ⧸ Kr) = 0 := fun x =>
    (Submodule.Quotient.mk_eq_zero Kr).2 x.2
  let f : (((ι → ℤ) ⧸ Kr) × Kr) →ₗ[ℤ] (ι → ℤ) := sec.coprod Kr.subtype
  let g' : (ι → ℤ) →ₗ[ℤ] (((ι → ℤ) ⧸ Kr) × Kr) :=
    Kr.mkQ.prod (LinearMap.codRestrict Kr (LinearMap.id - sec ∘ₗ Kr.mkQ) hker)
  let E : (((ι → ℤ) ⧸ Kr) × Kr) ≃ₗ[ℤ] (ι → ℤ) := LinearEquiv.ofLinear f g'
    (by ext a : 1; simp [f, g'])
    (by
      apply LinearMap.ext
      rintro ⟨q, x⟩
      apply Prod.ext
      · simp [f, g', hsec'', hφk]
      · apply Subtype.ext
        simp [f, g', hsec'', hφk])
  let B := (βQ.prod κ).map E
  have hBl : ∀ j, B (Sum.inl j) = sec (βQ j) := fun j => by simp [B, E, f]
  have hBr : ∀ l, B (Sum.inr l) = (κ l : ι → ℤ) := fun l => by simp [B, E, f]
  have hBrepr : ∀ a j, B.repr a (Sum.inl j) = βQ.repr (Kr.mkQ a) j := fun a j => by simp [B, E, g']
  refine ⟨Module.finrank ℤ ((ι → ℤ) ⧸ Kr), c, B, ?_, ?_, fun l => ?_, fun a ha j => ?_, fun a => ?_⟩
  · have := Module.finrank_eq_card_basis B
    simp at this
    omega
  · refine ⟨fun j => laurentMonomial_ne_zero hu _, fun a γ hγ ha => ?_⟩
    rw [Valuation.comap_apply] at ha
    have h1 : ∑ j, a j • B (.inl j) ∈ Kr := ⟨γ, hγ, by
      rw [laurentMonomial_sum hu, map_prod, ← ha]
      exact Finset.prod_congr rfl fun j _ => by rw [laurentMonomial_zsmul, map_zpow₀]⟩
    have h2 : Kr.mkQ (∑ j, a j • B (.inl j)) = 0 := (Submodule.Quotient.mk_eq_zero Kr).2 h1
    simp only [map_sum, map_smul, hBl, hsec'] at h2
    exact funext (Fintype.linearIndependent_iff.1 βQ.linearIndependent a h2)
  · rw [hBr]; exact (κ l).2
  · rw [hBrepr, show Kr.mkQ a = 0 from (Submodule.Quotient.mk_eq_zero Kr).2 ha, map_zero]; rfl
  · show laurentMonomial u a = ∏ j, laurentMonomial u (B j) ^ B.repr a j
    conv_lhs => rw [← B.sum_repr a]
    rw [laurentMonomial_sum hu]
    exact Finset.prod_congr rfl fun j _ => laurentMonomial_zsmul _ _

end Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts
