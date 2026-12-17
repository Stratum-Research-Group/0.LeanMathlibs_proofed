import Foliation.AllRanks.Global.Stages.InitialSystemZigzag
import Foliation.AllRanks.Global.InvariantIdeals.EtaleLogDerivationSpanEquality

noncomputable section

set_option linter.style.haveILetI false

universe u

namespace Foliation.AllRanks.Global.Stages

open Desingularization.LogRegularModels Compat.Torification Resolution Stages InvariantIdeals

variable {k E : Type u} [Field k] [Field E] [Algebra k E] (K : IntermediateField k E)

theorem derivation_finsetSum_apply_field {ι : Type*} (s : Finset ι) (D : ι → Derivation k E E) (x : E) :
    (∑ c ∈ s, D c) x = ∑ c ∈ s, D c x := by
  rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  rfl

theorem mem_TB_iff_mem_foliationLogDerivationExtensions (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K) (B : Subalgebra k E)
    (θ : Derivation k E E) : θ ∈ foliationLogTangent K F X π B ↔ θ ∈ foliationLogDerivationExtensions K F B (idealOnChart K X π B) := by
  rw [mem_foliationLogDerivationExtensions_iff]
  constructor
  · rintro ⟨hF, hB, hI⟩
    refine ⟨hF, hB, fun x _ hxP => ?_⟩
    rw [mem_spanIn_idealOnChart_iff] at hxP ⊢
    exact hI x hxP
  · rintro ⟨hF, hB, hI⟩
    refine ⟨hF, hB, fun f hf => ?_⟩
    exact (mem_spanIn_idealOnChart_iff K X π B _).1 (hI f hf.1 ((mem_spanIn_idealOnChart_iff K X π B f).2 hf))

theorem derivation_eq_of_eqOn_algebraic [CharZero k] {A : Subalgebra k E} (hA : ∀ y : E, IsAlgebraic A y)
    (D D' : Derivation k E E) (h : ∀ x ∈ A, D x = D' x) : D = D' := by
  rw [← sub_eq_zero]
  set Dd := D - D' with hDd
  have h0 : ∀ x ∈ A, Dd x = 0 := fun x hx => by rw [hDd, Derivation.sub_apply, h x hx, sub_self]
  let L := IntermediateField.adjoin k (A : Set E)
  have hL : ∀ x ∈ L, Dd x = 0 := by
    intro x hx
    rw [IntermediateField.mem_adjoin_iff_div] at hx
    obtain ⟨r, hr, s, hs, hrs⟩ := hx
    rw [Algebra.adjoin_eq] at hr hs
    by_cases hs0 : s = 0
    · rw [hrs, hs0, div_zero, map_zero]
    · have e : x * s = r := by rw [hrs, div_mul_cancel₀ _ hs0]
      have := congrArg Dd e
      rw [Derivation.leibniz, h0 s hs, h0 r hr, smul_zero, zero_add, smul_eq_mul] at this
      exact (mul_eq_zero.1 this).resolve_left hs0
  haveI : Algebra.IsAlgebraic L E := ⟨fun y => by
    obtain ⟨p, hp, hpy⟩ := hA y
    let φ : A →+* L :=
      { toFun := fun a => ⟨a, IntermediateField.subset_adjoin k _ a.2⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hφ : Function.Injective φ := fun a b hab => Subtype.ext (congrArg (fun z : L => (z : E)) hab)
    refine ⟨p.map φ, (Polynomial.map_ne_zero_iff hφ).2 hp, ?_⟩
    have hc : (algebraMap L E).comp φ = algebraMap A E := RingHom.ext fun _ => rfl
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hc, ← Polynomial.aeval_def]
    exact hpy⟩
  haveI : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  haveI : Algebra.IsSeparable L E := Algebra.IsAlgebraic.isSeparable_of_perfectField
  haveI : Algebra.FormallyUnramified L E := Algebra.FormallyUnramified.of_isSeparable L E
  exact derivation_eq_zero_of_formallyUnramified_module (R := k) (S := L) (T := E) (M := E) Dd (fun s => hL s s.2)

def conjDerivation (σ : E ≃ₐ[K] E) (θ : Derivation k E E) : Derivation k E E :=
  Derivation.mk' ((σ.toAlgHom.restrictScalars k).toLinearMap ∘ₗ θ.toLinearMap ∘ₗ
      (σ.symm.toAlgHom.restrictScalars k).toLinearMap) (fun x y => by
    show σ (θ (σ.symm (x * y))) = x • σ (θ (σ.symm y)) + y • σ (θ (σ.symm x))
    rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, σ.apply_symm_apply,
      σ.apply_symm_apply, smul_eq_mul, smul_eq_mul])

theorem conjDerivation_apply (σ : E ≃ₐ[K] E) (θ : Derivation k E E) (x : E) : conjDerivation K σ θ x = σ (θ (σ.symm x)) := rfl

theorem apply_mem_spanIn_autImage (σ : E ≃ₐ[K] E) {C : Subalgebra k E} {P : Set E} {y : E} (hy : y ∈ spanIn C P) :
    σ y ∈ spanIn (autImage K σ C) (σ '' P) := by
  refine Submodule.span_induction (p := fun y _ => σ y ∈ spanIn (autImage K σ C) (σ '' P)) ?_ ?_ ?_ ?_ hy
  · intro x hx; exact Submodule.subset_span ⟨x, hx, rfl⟩
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro x z _ _ hx hz; rw [map_add]; exact Submodule.add_mem _ hx hz
  · intro r x _ hx
    have hr : σ (r : E) ∈ autImage K σ C := ⟨r, r.2, rfl⟩
    have : σ (r • x) = (⟨σ (r : E), hr⟩ : autImage K σ C) • σ x := map_mul σ (r : E) x
    rw [this]; exact Submodule.smul_mem _ _ hx

theorem autImage_symm_autImage'' (σ : E ≃ₐ[K] E) (C : Subalgebra k E) : autImage K σ.symm (autImage K σ C) = C := by
  ext x
  constructor
  · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
    show σ.symm (σ z) ∈ C
    rw [σ.symm_apply_apply]; exact hz
  · intro hx
    exact ⟨σ x, ⟨x, hx, rfl⟩, σ.symm_apply_apply x⟩

theorem algEquiv_symm_image_image (σ : E ≃ₐ[K] E) (P : Set E) : σ.symm '' (σ '' P) = P := by
  rw [Set.image_image]
  simp

theorem conjDerivation_mem_extendedFoliation (F : Submodule K (Derivation k K K)) (σ : E ≃ₐ[K] E) {θ : Derivation k E E}
    (hθ : θ ∈ Statement.RationalCharts.extendedFoliation K F) : conjDerivation K σ θ ∈ Statement.RationalCharts.extendedFoliation K F := by
  refine Submodule.span_induction (p := fun θ _ => conjDerivation K σ θ ∈ Statement.RationalCharts.extendedFoliation K F) ?_ ?_ ?_ ?_ hθ
  · rintro θ0 ⟨D, hD, hθ0⟩
    refine Submodule.subset_span ⟨D, hD, fun a => ?_⟩
    rw [conjDerivation_apply]
    have h1 : σ.symm (a : E) = a := σ.symm.commutes a
    have h2 : σ ((D a : K) : E) = ((D a : K) : E) := σ.commutes (D a)
    rw [h1, hθ0 a, h2]
  · have : conjDerivation K σ 0 = 0 := Derivation.ext fun x => by simp [conjDerivation_apply]
    rw [this]; exact Submodule.zero_mem _
  · intro x y _ _ hx hy
    have : conjDerivation K σ (x + y) = conjDerivation K σ x + conjDerivation K σ y := Derivation.ext fun z => by
      simp [conjDerivation_apply, map_add]
    rw [this]; exact Submodule.add_mem _ hx hy
  · intro e x _ hx
    have : conjDerivation K σ (e • x) = σ e • conjDerivation K σ x := Derivation.ext fun z => by
      simp [conjDerivation_apply, Derivation.smul_apply, smul_eq_mul, map_mul]
    rw [this]; exact Submodule.smul_mem _ _ hx

theorem conjDerivation_mem_foliationLogDerivationExtensions (F : Submodule K (Derivation k K K)) (σ : E ≃ₐ[K] E) {C : Subalgebra k E} {P : Set E}
    {θ : Derivation k E E} (hθ : θ ∈ foliationLogDerivationExtensions K F C P) : conjDerivation K σ θ ∈ foliationLogDerivationExtensions K F (autImage K σ C) (σ '' P) := by
  rw [mem_foliationLogDerivationExtensions_iff] at hθ ⊢
  obtain ⟨hF, hC, hI⟩ := hθ
  refine ⟨conjDerivation_mem_extendedFoliation K F σ hF, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    show σ (θ (σ.symm (σ x))) ∈ autImage K σ C
    rw [σ.symm_apply_apply]
    exact ⟨θ x, hC x hx, rfl⟩
  · intro x hx hxP
    have hx' := apply_mem_spanIn_autImage K σ.symm hxP
    rw [autImage_symm_autImage'', algEquiv_symm_image_image] at hx'
    have hxC : σ.symm x ∈ C := by
      obtain ⟨y, hy, rfl⟩ := hx
      show σ.symm (σ y) ∈ C
      rw [σ.symm_apply_apply]; exact hy
    exact apply_mem_spanIn_autImage K σ (hI _ hxC hx')

theorem foliationLogDerivationExtensions_congr_spanIn (F : Submodule K (Derivation k K K)) {C : Subalgebra k E} {P P' : Set E}
    (h : spanIn C P = spanIn C P') : foliationLogDerivationExtensions K F C P = foliationLogDerivationExtensions K F C P' := by
  ext θ
  rw [mem_foliationLogDerivationExtensions_iff, mem_foliationLogDerivationExtensions_iff, h]

theorem exists_coeff_of_mem_derivationSpan {O : Subalgebra k E} {S : Set (Derivation k E E)} {ρ : ℕ} (θ : Fin ρ → Derivation k E E)
    (hS : ∀ δ ∈ S, ∃ f : Fin ρ → E, (∀ a, f a ∈ O) ∧ δ = ∑ a, f a • θ a) {η : Derivation k E E}
    (hη : η ∈ derivationSpan (O : Set E) S) : ∃ g : Fin ρ → E, (∀ a, g a ∈ O) ∧ η = ∑ a, g a • θ a := by
  obtain ⟨n, c, δ, hc, hδ, rfl⟩ := hη
  choose f hf hfe using fun i => hS (δ i) (hδ i)
  refine ⟨fun a => ∑ i, c i * f i a, fun a => Subalgebra.sum_mem _ (fun i _ => O.mul_mem (hc i) (hf i a)), ?_⟩
  conv_lhs => rw [show (fun i => c i • δ i) = fun i => c i • ∑ a, f i a • θ a from funext fun i => by rw [← hfe i]]
  simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
  rw [Finset.sum_comm]

end Foliation.AllRanks.Global.Stages

namespace Foliation.AllRanks.Global.Stages

open Desingularization.LogRegularModels Compat.Torification Resolution InvariantIdeals Stages

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

def PullbackIdealsAgree (Good : CoverGoodness k E) : Prop :=
  IsAlgClosed k → CharZero k → IsAlgClosed E →
  ∀ (K : IntermediateField k E), Algebra.IsAlgebraic K E →
  ∀ (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K) (V Y : Model k K) (CS : ChartSystem k E K),
    IsCoveredPair K Good F X π V Y CS →
    ∀ (c c' : CS.ι) (σ : E ≃ₐ[K] E) (C : Subalgebra k E), IsEtaleOver (CS.admissibleCover c) C → IsEtaleOver (autImage K σ (CS.admissibleCover c')) C →
      spanIn C (idealOnChart K X π (CS.admissibleCover c)) = spanIn C (σ '' idealOnChart K X π (CS.admissibleCover c'))

theorem tangentBasesCompatible_of_pullbackIdealsAgree (Good : CoverGoodness k E) (hI : PullbackIdealsAgree Good) : TangentBasesCompatible Good := by
  intro hk hc hE K halg F X π V Y CS hcov ρ n P hP c c' σ θ θ' hθ hθ' Q hQ
  haveI := hc
  have hcp := hcov.2.2.2.2.2.2.2.2.1
  have H4 := hcov.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hEA, hEA'⟩ := (H4 c c' σ).2 Q hQ
  obtain ⟨-, gA, hgA, hgAQ, egA⟩ := hEA
  obtain ⟨-, gA', hgA', hgA'Q, egA'⟩ := hEA'
  have hgA0 := InitialZigzag.ne_zero_of_not_mem_idealSet hgAQ
  have hgA'0 := InitialZigzag.ne_zero_of_not_mem_idealSet hgA'Q
  have hw : gA * gA' ∈ (fibreProductNormalization K (CS.admissibleCover c) (CS.admissibleCover c') σ) := (fibreProductNormalization K (CS.admissibleCover c) (CS.admissibleCover c') σ).mul_mem hgA hgA'
  have hwQ : gA * gA' ∉ idealSet Q := InitialZigzag.mul_not_mem_idealSet hQ hgA hgA' hgAQ hgA'Q
  have eC : IsEtaleOver (CS.admissibleCover c) (awayE (fibreProductNormalization K (CS.admissibleCover c) (CS.admissibleCover c') σ) (gA * gA')) := isEtaleOver_awayE_mul hgA hgA' hgA0 hgA'0 egA
  have eC' : IsEtaleOver (autImage K σ (CS.admissibleCover c')) (awayE (fibreProductNormalization K (CS.admissibleCover c) (CS.admissibleCover c') σ) (gA * gA')) := by
    have := isEtaleOver_awayE_mul hgA' hgA hgA'0 hgA0 egA'
    rwa [mul_comm] at this
  have hAfg : (CS.admissibleCover c).FG := (hcp c).2.2.1.2.1.1
  have hA'fg : (CS.admissibleCover c').FG := (hcp c').2.2.1.2.1.1
  have halgA : ∀ y : E, IsAlgebraic (CS.admissibleCover c) y := isAlgebraic_over_of_toE_le K halg (CS.base c) (hcp c).1 _ (hcp c).2.2.1.1
  have halgA' : ∀ y : E, IsAlgebraic (CS.admissibleCover c') y :=
    isAlgebraic_over_of_toE_le K halg (CS.base c') (hcp c').1 _ (hcp c').2.2.1.1
  have hKA : K ≤ fractionFieldIn (CS.admissibleCover c) := by
    intro a ha
    obtain ⟨x, hx, y, hy, -, hxy⟩ := (hcp c).1.2.1 ⟨a, ha⟩
    have e : a = ((x : K) : E) / ((y : K) : E) := by
      have := congrArg (fun z : K => (z : E)) hxy
      simpa using this
    rw [e]
    exact IntermediateField.div_mem _
      (IntermediateField.subset_adjoin k _ ((hcp c).2.2.1.1 ⟨x, hx, rfl⟩))
      (IntermediateField.subset_adjoin k _ ((hcp c).2.2.1.1 ⟨y, hy, rfl⟩))
  have hKA' : K ≤ fractionFieldIn (autImage K σ (CS.admissibleCover c')) := by
    intro a ha
    obtain ⟨x, hx, y, hy, -, hxy⟩ := (hcp c').1.2.1 ⟨a, ha⟩
    have e : a = σ ((x : K) : E) / σ ((y : K) : E) := by
      have h1 : σ ((x : K) : E) = ((x : K) : E) := σ.commutes x
      have h2 : σ ((y : K) : E) = ((y : K) : E) := σ.commutes y
      rw [h1, h2]
      have := congrArg (fun z : K => (z : E)) hxy
      simpa using this
    rw [e]
    exact IntermediateField.div_mem _
      (IntermediateField.subset_adjoin k _ ⟨_, (hcp c').2.2.1.1 ⟨x, hx, rfl⟩, rfl⟩)
      (IntermediateField.subset_adjoin k _ ⟨_, (hcp c').2.2.1.1 ⟨y, hy, rfl⟩, rfl⟩)
  have hP'sub : σ '' idealOnChart K X π (CS.admissibleCover c') ⊆ autImage K σ (CS.admissibleCover c') := by
    rintro _ ⟨x, hx, rfl⟩; exact ⟨x, hx.1, rfl⟩

  obtain ⟨θ0, hθ0TB, hθ0, hθ0span⟩ := (hP c).2.2.2
  obtain ⟨θ0', hθ0'TB, hθ0', hθ0'span⟩ := (hP c').2.2.2
  have hθeq : ∀ a, θ a = θ0 a := fun a => derivation_eq_of_eqOn_algebraic halgA _ _ (fun x hx => by
    rw [← hθ a ⟨x, hx⟩, hθ0 a ⟨x, hx⟩])
  have hθeq' : ∀ a, θ' a = θ0' a := fun a => derivation_eq_of_eqOn_algebraic halgA' _ _ (fun x hx => by
    rw [← hθ' a ⟨x, hx⟩, hθ0' a ⟨x, hx⟩])
  have hspanA : ∀ δ ∈ foliationLogDerivationExtensions K F (CS.admissibleCover c) (idealOnChart K X π (CS.admissibleCover c)),
      ∃ f : Fin ρ → E, (∀ a, f a ∈ (awayE (fibreProductNormalization K (CS.admissibleCover c) (CS.admissibleCover c') σ) (gA * gA'))) ∧ δ = ∑ a, f a • θ a := by
    intro δ hδ
    obtain ⟨f, hf⟩ := hθ0span δ ((mem_TB_iff_mem_foliationLogDerivationExtensions K F X π _ δ).2 hδ)
    refine ⟨fun a => (f a : E), fun a => eC.1 (f a).2, derivation_eq_of_eqOn_algebraic halgA _ _ (fun x hx => ?_)⟩
    rw [hf x hx, derivation_finsetSum_apply_field]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Derivation.smul_apply, smul_eq_mul, hθeq a]
  have hspanA' : ∀ δ ∈ foliationLogDerivationExtensions K F (autImage K σ (CS.admissibleCover c')) (σ '' idealOnChart K X π (CS.admissibleCover c')),
      ∃ f : Fin ρ → E, (∀ a, f a ∈ (awayE (fibreProductNormalization K (CS.admissibleCover c) (CS.admissibleCover c') σ) (gA * gA'))) ∧ δ = ∑ a, f a • conjDerivation K σ (θ' a) := by
    intro δ hδ
    have h1 := conjDerivation_mem_foliationLogDerivationExtensions K F σ.symm hδ
    rw [autImage_symm_autImage'', algEquiv_symm_image_image] at h1
    obtain ⟨f, hf⟩ := hθ0'span _ ((mem_TB_iff_mem_foliationLogDerivationExtensions K F X π _ _).2 h1)
    refine ⟨fun a => σ (f a : E), fun a => eC'.1 ⟨(f a : E), (f a).2, rfl⟩, ?_⟩
    have h2 : conjDerivation K σ.symm δ = ∑ a, (f a : E) • θ' a := derivation_eq_of_eqOn_algebraic halgA' _ _ (fun x hx => by
      rw [hf x hx, derivation_finsetSum_apply_field]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Derivation.smul_apply, smul_eq_mul, hθeq' a])
    apply Derivation.ext
    intro x
    have h3 := congrArg (fun D : Derivation k E E => D (σ.symm x)) h2
    simp only [conjDerivation_apply, AlgEquiv.symm_symm, AlgEquiv.apply_symm_apply, derivation_finsetSum_apply_field, Derivation.smul_apply,
      smul_eq_mul] at h3
    have h4 := congrArg σ h3
    rw [AlgEquiv.apply_symm_apply, map_sum] at h4
    rw [h4, derivation_finsetSum_apply_field]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [map_mul, Derivation.smul_apply, smul_eq_mul, conjDerivation_apply]
  have hθT : ∀ a, θ a ∈ foliationLogDerivationExtensions K F (awayE (fibreProductNormalization K (CS.admissibleCover c) (CS.admissibleCover c') σ) (gA * gA')) (idealOnChart K X π (CS.admissibleCover c)) := fun a =>
    foliationLogDerivationExtensions_subset_of_isEtaleOver K F (CS.admissibleCover c) (awayE (fibreProductNormalization K (CS.admissibleCover c) (CS.admissibleCover c') σ) (gA * gA')) _ (fun x (hx : x ∈ idealOnChart K X π (CS.admissibleCover c)) => hx.1) eC (θ a) ((mem_TB_iff_mem_foliationLogDerivationExtensions K F X π _ _).1 (hθeq a ▸ hθ0TB a))
  have hηT : ∀ a, conjDerivation K σ (θ' a) ∈ foliationLogDerivationExtensions K F (awayE (fibreProductNormalization K (CS.admissibleCover c) (CS.admissibleCover c') σ) (gA * gA')) (σ '' idealOnChart K X π (CS.admissibleCover c')) := fun a =>
    foliationLogDerivationExtensions_subset_of_isEtaleOver K F (autImage K σ (CS.admissibleCover c')) (awayE (fibreProductNormalization K (CS.admissibleCover c) (CS.admissibleCover c') σ) (gA * gA')) _ hP'sub eC' _
      (conjDerivation_mem_foliationLogDerivationExtensions K F σ ((mem_TB_iff_mem_foliationLogDerivationExtensions K F X π _ _).1 (hθeq' a ▸ hθ0'TB a)))
  have hcong := foliationLogDerivationExtensions_congr_spanIn K F (hI hk hc hE K halg F X π V Y CS hcov c c' σ (awayE (fibreProductNormalization K (CS.admissibleCover c) (CS.admissibleCover c') σ) (gA * gA')) eC eC')
  have s1 := foliationLogDerivationExtensions_etale_eq_span K halg F (CS.admissibleCover c) (awayE (fibreProductNormalization K (CS.admissibleCover c) (CS.admissibleCover c') σ) (gA * gA')) (idealOnChart K X π (CS.admissibleCover c)) hAfg hKA (fun x hx => hx.1) eC
  have s2 := foliationLogDerivationExtensions_etale_eq_span K halg F (autImage K σ (CS.admissibleCover c')) (awayE (fibreProductNormalization K (CS.admissibleCover c) (CS.admissibleCover c') σ) (gA * gA')) (σ '' idealOnChart K X π (CS.admissibleCover c')) (hA'fg.map _) hKA' hP'sub eC'
  have hG : ∀ a, ∃ g : Fin ρ → E, (∀ b, g b ∈ (awayE (fibreProductNormalization K (CS.admissibleCover c) (CS.admissibleCover c') σ) (gA * gA'))) ∧ conjDerivation K σ (θ' a) = ∑ b, g b • θ b := fun a => by
    have h := hηT a
    rw [← hcong, s1] at h
    exact exists_coeff_of_mem_derivationSpan θ hspanA h
  have hH : ∀ a, ∃ h : Fin ρ → E, (∀ b, h b ∈ (awayE (fibreProductNormalization K (CS.admissibleCover c) (CS.admissibleCover c') σ) (gA * gA'))) ∧ θ a = ∑ b, h b • conjDerivation K σ (θ' b) := fun a => by
    have h := hθT a
    rw [hcong, s2] at h
    exact exists_coeff_of_mem_derivationSpan _ hspanA' h
  choose G hGmem hGrel using hG
  choose H hHmem hHrel using hH

  have hHG : ∀ a c0, ∑ b, H a b * G b c0 = if a = c0 then 1 else 0 := by
    intro a
    have key : ∀ y : CS.admissibleCover c, ∑ c0, (∑ b, H a b * G b c0 - if a = c0 then 1 else 0) *
        ((P.δ c c0 y : CS.admissibleCover c) : E) = 0 := by
      intro y
      have e1 : θ a y = ∑ b, H a b * ∑ c0, G b c0 * θ c0 y := by
        conv_lhs => rw [hHrel a]
        rw [derivation_finsetSum_apply_field]
        refine Finset.sum_congr rfl (fun b _ => ?_)
        rw [Derivation.smul_apply, smul_eq_mul, hGrel b, derivation_finsetSum_apply_field]
        simp only [Derivation.smul_apply, smul_eq_mul]
      have hs : ∑ c0, (∑ b, H a b * G b c0 - if a = c0 then 1 else 0) * θ c0 y =
          (∑ b, H a b * ∑ c0, G b c0 * θ c0 y) - θ a y := by
        simp only [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, if_true, mul_assoc]
        rw [Finset.sum_comm]
      simp only [hθ]
      rw [hs, ← e1, sub_self]
    have hind : ∀ c1 : Fin ρ → CS.admissibleCover c, (∀ x, ∑ a, c1 a * P.δ c a x = 0) → c1 = 0 := by
      letI := algebraOfLe (P.base_le c); exact (hP c).1.linearIndependent
    have h0 := coeff_eq_zero_of_independent_over_field (P.δ c) hind _ key
    intro c0
    have := congrFun h0 c0
    simpa [sub_eq_zero] using this
  let Gm : Matrix (Fin ρ) (Fin ρ) (awayE (fibreProductNormalization K (CS.admissibleCover c) (CS.admissibleCover c') σ) (gA * gA')) := Matrix.of fun a b => ⟨G a b, hGmem a b⟩
  let Hm : Matrix (Fin ρ) (Fin ρ) (awayE (fibreProductNormalization K (CS.admissibleCover c) (CS.admissibleCover c') σ) (gA * gA')) := Matrix.of fun a b => ⟨H a b, hHmem a b⟩
  have hHGm : Hm * Gm = 1 := by
    ext a c0
    rw [Matrix.mul_apply, AddSubmonoidClass.coe_finsetSum]
    show ∑ b, H a b * G b c0 = ((1 : Matrix (Fin ρ) (Fin ρ) (awayE (fibreProductNormalization K (CS.admissibleCover c) (CS.admissibleCover c') σ) (gA * gA'))) a c0 : E)
    rw [hHG, Matrix.one_apply]
    split_ifs <;> rfl
  have hdet : Hm.det * Gm.det = 1 := by rw [← Matrix.det_mul, hHGm, Matrix.det_one]
  have hGd : (algebraMap (awayE (fibreProductNormalization K (CS.admissibleCover c) (CS.admissibleCover c') σ) (gA * gA')) E) Gm.det = (Matrix.of G).det := by
    rw [RingHom.map_det]
    congr 1
  have hHd : (algebraMap (awayE (fibreProductNormalization K (CS.admissibleCover c) (CS.admissibleCover c') σ) (gA * gA')) E) Hm.det = (Matrix.of H).det := by
    rw [RingHom.map_det]
    congr 1
  have hdetE : (Matrix.of H).det * (Matrix.of G).det = 1 := by
    rw [← hGd, ← hHd, ← map_mul, hdet, map_one]
  have hG0 : (Matrix.of G).det ≠ 0 := right_ne_zero_of_mul_eq_one hdetE
  refine ⟨gA * gA', hw, hwQ, Matrix.of G, fun a b => hGmem a b, hG0, ?_, fun a x => ?_⟩
  · rw [show ((Matrix.of G).det)⁻¹ = (Matrix.of H).det from (eq_inv_of_mul_eq_one_left hdetE).symm, ← hHd]
    exact Hm.det.2
  · have := congrArg (fun D : Derivation k E E => D x) (hGrel a)
    simp only [conjDerivation_apply, derivation_finsetSum_apply_field, Derivation.smul_apply, smul_eq_mul] at this
    simpa using this

end Foliation.AllRanks.Global.Stages

namespace Foliation.AllRanks.Global.Stages

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem initialStageZigzagOverFibreJoin_of_pullbackIdealsAgree (Good : CoverGoodness k E) (hI : PullbackIdealsAgree Good) : InitialStageZigzagOverFibreJoin Good :=
  initialStageZigzagOverFibreJoin_of_tangentBasesCompatible Good (tangentBasesCompatible_of_pullbackIdealsAgree Good hI)

theorem initialStageSystemExists_of_pullbackIdealsAgree (Good : CoverGoodness k E) (hI : PullbackIdealsAgree Good) (hPin : InitialStageDerivationsLift Good) (hPg : InitialStageLiftsAtDivisorialValuations Good) :
    InitialStageSystemExists Good :=
  initialStageSystemExists_of_tangentBasesCompatible Good (tangentBasesCompatible_of_pullbackIdealsAgree Good hI) hPin hPg

end Foliation.AllRanks.Global.Stages
