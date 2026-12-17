import Desingularization.LogResolution.FFiniteResolution.PBasis.AffineModelCompletion.CenterLocalization
import Desingularization.LogResolution.ValuationCharts.CenterSubalgebra
open scoped NNReal IntermediateField
open IsLocalRing

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion

open Desingularization.LogResolution.ThickLocalUniformization Desingularization.LogResolution.FFiniteRings.GroundFieldChange

universe u

section
variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0)

theorem isPBasis_comp_ringEquiv {R R' : Type u} [CommRing R] [CommRing R'] (φ : R ≃+* R') {ι : Type} [Fintype ι]
    [DecidableEq ι] (t : ι → R) (ht : IsPBasis p t) : IsPBasis p (φ ∘ t) := by
  have hm : ∀ I, φ (pMonomial p t I) = pMonomial p (φ ∘ t) I := fun I => by
    unfold pMonomial; rw [map_prod]; simp only [map_pow, Function.comp]
  have hm' : ∀ I, φ.symm (pMonomial p (φ ∘ t) I) = pMonomial p t I := fun I => by
    rw [← hm, RingEquiv.symm_apply_apply]
  intro f'
  obtain ⟨a, ha, hu⟩ := ht (φ.symm f')
  refine ⟨fun I => φ (a I), ?_, ?_⟩
  · have := congrArg φ ha
    simp only [RingEquiv.apply_symm_apply, map_sum, map_mul, map_pow, hm] at this
    exact this
  · intro b hb
    have h2 : (fun I => φ.symm (b I)) = a := hu _ (by
      have := congrArg φ.symm hb
      simp only [map_sum, map_mul, map_pow, hm'] at this
      exact this)
    funext I
    have := congrFun h2 I
    rw [← this, RingEquiv.apply_symm_apply]

theorem exists_conductor_of_isAffineModel (hCond : ExistsConductorPBasisLocalization.{u} p) (κ : Subfield Ω) (L : IntermediateField κ Ω) (hκ : IsFFinite κ p)
    (A : Subalgebra κ Ω) (hA : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion.IsAffineModel w L A) {N : ℕ} (τ : Fin N → L) (hτ : IsPBasis p τ)
    (hτA : ∀ i, ((τ i : L) : Ω) ∈ A) :
    ∃ j ∈ A, j ≠ 0 ∧ ∀ a ∈ A, ∃ c : (Fin N → Fin p) → Ω, (∀ I, c I ∈ A) ∧
      j ^ p * a = ∑ I, pMonomial p (fun i => ((τ i : L) : Ω)) I * c I ^ p := by
  classical
  obtain ⟨hfg, -, hfr⟩ := hA
  have hAL : ∀ a ∈ A, a ∈ L := fun a ha => (hfr a).2 ⟨a, ha, 1, A.one_mem, by simp⟩
  have : CharP A p := charP_of_injective_algebraMap (algebraMap κ A).injective p
  have : Algebra.FiniteType κ A := (Subalgebra.fg_iff_finiteType A).1 hfg
  let ι0 : A →+* L :=
    { toFun := fun a => ⟨a, hAL a a.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl }
  let _ : Algebra A L := ι0.toAlgebra
  have hinj : Function.Injective (algebraMap A L) := fun a b h =>
    Subtype.ext (congrArg (fun z : L => (z : Ω)) h)
  have : FaithfulSMul A L := (faithfulSMul_iff_algebraMap_injective A L).2 hinj
  have : IsFractionRing A L := IsFractionRing.of_field (R := A) (K := L) (fun z => by
    obtain ⟨g, hg, h, hh, he⟩ := (hfr z).1 z.2
    refine ⟨⟨g, hg⟩, ⟨h, hh⟩, Subtype.ext ?_⟩
    rw [IntermediateField.coe_div]; exact he)
  let φ : L ≃+* FractionRing A := (FractionRing.algEquiv A L).symm.toRingEquiv
  let τ' : Fin N → A := fun i => ⟨τ i, hτA i⟩
  have hφτ : ∀ i, φ (τ i) = algebraMap A (FractionRing A) (τ' i) := by
    intro i
    have : τ i = algebraMap A L (τ' i) := Subtype.ext rfl
    rw [this]; exact (FractionRing.algEquiv A L).symm.commutes _
  have hpb : IsPBasis p (algebraMap A (FractionRing A) ∘ τ') := by
    have := isPBasis_comp_ringEquiv φ τ hτ
    have e : (φ ∘ τ) = algebraMap A (FractionRing A) ∘ τ' := funext hφτ
    rwa [e] at this
  obtain ⟨j, hj0, hj, -⟩ := hCond κ A hκ τ' hpb
  refine ⟨(j : Ω), j.2, fun h => hj0 (Subtype.ext h), ?_⟩
  intro a ha
  obtain ⟨b, hb⟩ := hj ⟨a, ha⟩
  refine ⟨fun I => (b I : Ω), fun I => (b I).2, ?_⟩
  have := congrArg (fun z : A => (z : Ω)) hb
  simpa [pMonomial] using this

theorem exists_common_denominator_of_fg {k : Type u} [Field k] [Algebra k Ω] (A B : Subalgebra k Ω) (L : Set Ω)
    (hfrac : ∀ f ∈ L, ∃ g ∈ A, ∃ h ∈ A, f = g / h) (hB : B.FG) (hBL : ∀ f ∈ B, f ∈ L) :
    ∃ b ∈ A, b ≠ 0 ∧ ∀ f ∈ B, ∃ n : ℕ, b ^ n * f ∈ A := by
  classical
  obtain ⟨s, hs⟩ := hB
  have hd : ∀ f ∈ s, ∃ d ∈ A, d ≠ 0 ∧ d * f ∈ A := by
    intro f hf
    have hfB : f ∈ B := hs ▸ Algebra.subset_adjoin hf
    obtain ⟨g, hg, h, hh, rfl⟩ := hfrac f (hBL f hfB)
    by_cases h0 : h = 0
    · exact ⟨1, A.one_mem, one_ne_zero, by simp [h0]⟩
    · exact ⟨h, hh, h0, by rw [mul_div_cancel₀ g h0]; exact hg⟩
  choose! d hdA hd0 hdf using hd
  have hbA : (∏ f ∈ s, d f) ∈ A := Subalgebra.prod_mem _ (fun f hf => hdA f hf)
  refine ⟨∏ f ∈ s, d f, hbA, Finset.prod_ne_zero_iff.mpr (fun f hf => hd0 f hf), ?_⟩
  intro f hf
  rw [← hs] at hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    refine ⟨1, ?_⟩
    rw [pow_one, ← Finset.mul_prod_erase s d hx, mul_comm (d x), mul_assoc]
    exact A.mul_mem (Subalgebra.prod_mem _ (fun f hf => hdA f (Finset.mem_of_mem_erase hf))) (hdf x hx)
  | algebraMap c => exact ⟨0, by simpa using A.algebraMap_mem c⟩
  | add x y _ _ hx hy =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨m, hm⟩ := hy
    refine ⟨n + m, ?_⟩
    rw [mul_add]
    refine A.add_mem ?_ ?_
    · have : (∏ f ∈ s, d f) ^ (n + m) * x = (∏ f ∈ s, d f) ^ m * ((∏ f ∈ s, d f) ^ n * x) := by ring
      rw [this]; exact A.mul_mem (A.pow_mem hbA _) hn
    · have : (∏ f ∈ s, d f) ^ (n + m) * y = (∏ f ∈ s, d f) ^ n * ((∏ f ∈ s, d f) ^ m * y) := by ring
      rw [this]; exact A.mul_mem (A.pow_mem hbA _) hm
  | mul x y _ _ hx hy =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨m, hm⟩ := hy
    refine ⟨n + m, ?_⟩
    have : (∏ f ∈ s, d f) ^ (n + m) * (x * y) = ((∏ f ∈ s, d f) ^ n * x) * ((∏ f ∈ s, d f) ^ m * y) := by ring
    rw [this]; exact A.mul_mem hn hm

theorem exists_eq_div_of_isFractionRing_map {κ : Subfield Ω} (L : IntermediateField κ Ω) (A : Subalgebra κ L) (hA : IsFractionRing A L) :
    ∀ f ∈ (L : Set Ω), ∃ g ∈ A.map L.val, ∃ h ∈ A.map L.val, f = g / h := by
  intro f hf
  obtain ⟨x, y, -, hxy⟩ := IsFractionRing.div_surjective (A := A) (⟨f, hf⟩ : L)
  refine ⟨((x : L) : Ω), ⟨x, x.2, rfl⟩, ((y : L) : Ω), ⟨y, y.2, rfl⟩, ?_⟩
  have := congrArg (fun z : L => (z : Ω)) hxy
  simp only [IntermediateField.coe_div] at this
  exact this.symm

def IsUnitMulLaurentMonomialOfSubalgebra {κ : Subfield Ω} {L : IntermediateField κ Ω} (R : Subalgebra κ L) {m : ℕ} (x : Fin m → R) (ψ : Ω) : Prop :=
  ∃ (e : Rˣ) (a : Fin m → ℤ), ψ = (((e : R) : L) : Ω) * ∏ i, (((x i : R) : L) : Ω) ^ a i

theorem monomialChartUniformization_of_isAffineModel (κ : Subfield Ω) (L : IntermediateField κ Ω) (hE : Desingularization.MonomialChartUniformization κ (Desingularization.restrict w L)) (A : Subalgebra κ Ω)
    (hA : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion.IsAffineModel w L A) (Ψ : Finset Ω) (hΨ : ∀ a ∈ Ψ, a ∈ L ∧ a ≠ 0) :
    ∃ (R : Subalgebra κ L) (x : Fin (Desingularization.rationalRank (Desingularization.restrict w L)) → R), Desingularization.IsValuationChart (Desingularization.restrict w L) R x ∧
      (∀ a ∈ A, a ∈ R.map L.val) ∧
      (∃ (s : Finset Ω) (b : Ω), (∀ a ∈ s, a ∈ A) ∧ b ∈ A ∧ b ≠ 0 ∧ IsUnitMulLaurentMonomialOfSubalgebra R x b ∧
        (∀ f ∈ A ⊔ Algebra.adjoin κ ((fun a => a / b) '' (s : Set Ω)), w f ≤ 1) ∧
        ∀ f, f ∈ R.map L.val ↔ f ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w (A ⊔ Algebra.adjoin κ ((fun a => a / b) '' (s : Set Ω)))) ∧
      ∀ ψ ∈ Ψ, IsUnitMulLaurentMonomialOfSubalgebra R x ψ := by
  classical
  obtain ⟨hfg, hle, hfr⟩ := hA
  have hAL : ∀ a ∈ A, a ∈ L := fun a ha => (hfr a).2 ⟨a, ha, 1, A.one_mem, by simp⟩
  set AL : Subalgebra κ L := A.comap L.val with hALdef
  have hmemAL : ∀ a (ha : a ∈ L), (⟨a, ha⟩ : L) ∈ AL ↔ a ∈ A := fun _ _ => Iff.rfl
  have hmap : AL.map L.val = A :=
    Subalgebra.map_comap_eq_self (fun a ha => ⟨⟨a, hAL a ha⟩, rfl⟩)
  have hALfg : AL.FG := Subalgebra.fg_of_fg_map AL L.val Subtype.val_injective (hmap ▸ hfg)
  have hfrac : IsFractionRing AL L := IsFractionRing.of_field (R := AL) (K := L) (fun z => by
    obtain ⟨g, hg, h, hh, he⟩ := (hfr z).1 z.2
    refine ⟨⟨⟨g, hAL g hg⟩, (hmemAL g _).2 hg⟩, ⟨⟨h, hAL h hh⟩, (hmemAL h _).2 hh⟩, Subtype.ext ?_⟩
    rw [IntermediateField.coe_div]; exact he)
  have hALle : ∀ f ∈ AL, Desingularization.restrict w L f ≤ 1 := fun f hf => hle _ hf
  set Ψ' : Finset L := Ψ.subtype (· ∈ L) with hΨ'def
  have h0 : (0 : L) ∉ Ψ' := by
    intro h
    rw [Finset.mem_subtype] at h
    exact (hΨ _ h).2 rfl
  obtain ⟨R, x, hch, hAR, hden, hψ⟩ := hE AL hALfg hfrac hALle Ψ' h0
  have hx0 : ∀ i, ((x i : R) : L) ≠ 0 := hch.2.1.1
  have hmono : ∀ {ψ : L}, Desingularization.IsUnitTimesMonomial R x ψ → IsUnitMulLaurentMonomialOfSubalgebra R x (ψ : Ω) := by
    intro ψ hm
    obtain ⟨e, a, he⟩ := hm
    refine ⟨e, a, ?_⟩
    have := congrArg L.val he
    simpa [map_mul, map_prod, map_zpow₀] using this
  refine ⟨R, x, hch, fun a ha => ⟨⟨a, hAL a ha⟩, hAR ((hmemAL a _).2 ha), rfl⟩, ?_, ?_⟩
  · obtain ⟨s, b, hs, hb, hbm, hrest⟩ := hden
    obtain ⟨hB1, hR⟩ := hrest
    set sΩ : Finset Ω := s.map (Function.Embedding.subtype _) with hsΩ
    set B : Subalgebra κ L := AL ⊔ Algebra.adjoin κ ((fun a => a / b) '' (s : Set L)) with hBdef
    have himg : (L.val : L →ₐ[κ] Ω) '' ((fun a => a / b) '' (s : Set L)) =
        (fun a => a / (b : Ω)) '' (sΩ : Set Ω) := by
      ext z
      simp only [Set.mem_image, Finset.mem_coe, hsΩ, Finset.coe_map, Function.Embedding.coe_subtype]
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
        exact ⟨(a : Ω), ⟨a, ha, rfl⟩, by simp⟩
      · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
        exact ⟨a / b, ⟨a, ha, rfl⟩, by simp⟩
    have hBmap : B.map L.val = A ⊔ Algebra.adjoin κ ((fun a => a / (b : Ω)) '' (sΩ : Set Ω)) := by
      rw [hBdef, Algebra.map_sup, hmap, AlgHom.map_adjoin, himg]
    have hb0 : b ≠ 0 := by
      obtain ⟨e, a, he⟩ := hbm
      rw [he]
      refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hx0 i))
      intro h
      have h2 := congrArg (fun z : R => (z : L)) (Units.mul_inv e)
      simp only [Subalgebra.coe_mul, h, zero_mul, OneMemClass.coe_one] at h2
      exact zero_ne_one h2
    refine ⟨sΩ, (b : Ω), ?_, (hmemAL _ b.2).1 hb, fun h => hb0 (Subtype.ext h), hmono hbm, ?_, ?_⟩
    · intro a ha
      rw [hsΩ, Finset.mem_map] at ha
      obtain ⟨a', ha', rfl⟩ := ha
      exact (hmemAL _ a'.2).1 (hs a' ha')
    · rw [← hBmap]
      rintro f ⟨g, hg, rfl⟩
      exact hB1 g hg
    · intro f
      rw [← hBmap]
      constructor
      · rintro ⟨r, hr, rfl⟩
        obtain ⟨g, hg, h, hh, hw, he⟩ := (hR r).1 hr
        refine ⟨(g : Ω), ⟨g, hg, rfl⟩, (h : Ω), ⟨h, hh, rfl⟩, hw, ?_⟩
        have := congrArg L.val he
        simpa using this
      · rintro ⟨_, ⟨g, hg, rfl⟩, _, ⟨h, hh, rfl⟩, hw, rfl⟩
        refine ⟨g / h, (hR (g / h)).2 ⟨g, hg, h, hh, hw, rfl⟩, by simp⟩
  · intro ψ hψm
    have hm : (⟨ψ, (hΨ ψ hψm).1⟩ : L) ∈ Ψ' := by rw [Finset.mem_subtype]; exact hψm
    exact hmono (hψ _ hm).1

theorem isUnitMulLaurentMonomial_of_ofSubalgebra {κ : Subfield Ω} {L : IntermediateField κ Ω} (R : Subalgebra κ L) {m : ℕ} (x : Fin m → R)
    {k : Type u} [Field k] [Algebra k Ω] (S : Subalgebra k Ω) (hRS : ∀ r : R, ((r : L) : Ω) ∈ S) {ψ : Ω}
    (h : IsUnitMulLaurentMonomialOfSubalgebra R x ψ) : IsUnitMulLaurentMonomial (S : Set Ω) (fun i => (((x i : R) : L) : Ω)) ψ := by
  obtain ⟨e, a, rfl⟩ := h
  have hmul : (((e : R) : L) : Ω) * (((e⁻¹ : Rˣ) : R) : L) = 1 := by
    rw [← IntermediateField.coe_mul, ← Subalgebra.coe_mul, Units.mul_inv]
    rfl
  refine ⟨(((e : R) : L) : Ω), hRS _, ?_, ?_, a, rfl⟩
  · intro h0; rw [h0, zero_mul] at hmul; exact zero_ne_one hmul
  · rw [← (eq_inv_of_mul_eq_one_right hmul)]; exact hRS _

end

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion
