import Desingularization.SemistableReduction.ResidueCharP.ChartFormDescent.RegularSemistable
open scoped NNReal
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

variable {k : Type u} [Field k] {vk : Valuation k ℝ≥0} {K : Type u} [Field K] [Algebra k K]

private theorem coe_ne_zero_of_notMem {A : Subalgebra vk.integer K} {p : Ideal A} {b : A} (hb : b ∉ p) : (b : K) ≠ 0 := fun h =>
  hb (by rw [show b = 0 from Subtype.ext h]; exact p.zero_mem)

private theorem isUnitIn_coe_iff {R : Subalgebra vk.integer K} (x : R) : IsUnitIn R (x : K) ↔ IsUnit x := by
  constructor
  · intro h
    exact IsUnit.of_mul_eq_one ⟨_, h.2.2⟩ (Subtype.ext (mul_inv_cancel₀ h.2.1))
  · rintro ⟨u, rfl⟩
    have e : ((u : R) : K) * ((u⁻¹ : Rˣ) : R) = 1 := by
      rw [← Subalgebra.coe_mul, Units.mul_inv]; rfl
    have hne : ((u : R) : K) ≠ 0 := left_ne_zero_of_mul_eq_one e
    refine ⟨(u : R).2, hne, ?_⟩
    rw [← eq_inv_of_mul_eq_one_right e]; exact ((u⁻¹ : Rˣ) : R).2

private theorem exists_eq_div_notMem_of_mem_localizationAt {A : Subalgebra vk.integer K} {p : Ideal A} (hp : p.IsPrime) {x : K} (hx : x ∈ localizationAt A p) :
    ∃ a b : A, b ∉ p ∧ x = (a : K) / b := by
  have h1 : (1 : A) ∉ p := fun h => hp.ne_top ((Ideal.eq_top_iff_one p).2 h)
  unfold localizationAt at hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨b, hb, rfl⟩
    · exact ⟨⟨x, hx⟩, 1, h1, by simp⟩
    · exact ⟨1, b, hb, by simp⟩
  | algebraMap c => exact ⟨algebraMap vk.integer A c, 1, h1, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, b, hb, rfl⟩ := hx
    obtain ⟨a', b', hb', rfl⟩ := hy
    refine ⟨a * b' + a' * b, b * b', fun h => (hp.mem_or_mem h).elim hb hb', ?_⟩
    rw [div_add_div _ _ (coe_ne_zero_of_notMem hb) (coe_ne_zero_of_notMem hb')]
    push_cast; ring
  | mul x y _ _ hx hy =>
    obtain ⟨a, b, hb, rfl⟩ := hx
    obtain ⟨a', b', hb', rfl⟩ := hy
    refine ⟨a * a', b * b', fun h => (hp.mem_or_mem h).elim hb hb', ?_⟩
    rw [div_mul_div_comm]; push_cast; rfl

private theorem exists_ringEquiv_localization_atPrime_localizationAt {A : Subalgebra vk.integer K} (p : Ideal A) [hp : p.IsPrime] :
    ∃ E : Localization.AtPrime p ≃+* localizationAt A p,
      ∀ a : A, ((E (algebraMap A (Localization.AtPrime p) a) : localizationAt A p) : K) = a := by
  have h : A ≤ localizationAt A p := fun _ hx => Algebra.subset_adjoin (Or.inl hx)
  let _ : Algebra A (localizationAt A p) := (Subalgebra.inclusion h).toRingHom.toAlgebra
  have hL : IsLocalization p.primeCompl (localizationAt A p) := by
    refine ⟨⟨fun y => ?_, fun z => ?_, fun {a b} e => ⟨1, ?_⟩⟩⟩
    · have h0 : ((y : A) : K) ≠ 0 := coe_ne_zero_of_notMem y.2
      exact IsUnit.of_mul_eq_one ⟨((y : A) : K)⁻¹, Algebra.subset_adjoin (Or.inr ⟨y, y.2, rfl⟩)⟩
        (Subtype.ext (mul_inv_cancel₀ h0))
    · obtain ⟨a, b, hb, e⟩ := exists_eq_div_notMem_of_mem_localizationAt hp z.2
      refine ⟨(a, ⟨b, hb⟩), Subtype.ext ?_⟩
      show (z : K) * b = a
      rw [e, div_mul_cancel₀ _ (coe_ne_zero_of_notMem hb)]
    · rw [show a = b from Subtype.ext (congrArg Subtype.val e :)]
  exact ⟨(IsLocalization.algEquiv p.primeCompl (Localization.AtPrime p) (localizationAt A p)).toRingEquiv, fun a =>
    congrArg Subtype.val ((IsLocalization.algEquiv p.primeCompl (Localization.AtPrime p) (localizationAt A p)).commutes a)⟩

theorem regularSemistableOfLocalizationAtPrime : RegularSemistableOfLocalizationAtPrime.{u} := by
  intro k _ vk K _ _ A 𝔮 _ ϖ hR
  obtain ⟨hreg, hss⟩ := hR
  obtain ⟨E, hE⟩ := exists_ringEquiv_localization_atPrime_localizationAt 𝔮
  have hϖS : (ϖ : K) ∈ localizationAt A 𝔮 := Algebra.subset_adjoin (Or.inl ϖ.2)
  refine ⟨IsRegularLocalRing.of_ringEquiv E, hϖS, fun hn => ?_⟩
  have hnu : ¬ IsUnit (algebraMap A (Localization.AtPrime 𝔮) ϖ) := fun hu => hn.2 (by
    rw [← hE ϖ]
    exact (isUnitIn_coe_iff _).2 (hu.map E))
  obtain ⟨m, z, I, e, hI, hz, hdim, hϖ⟩ := hss hnu
  refine ⟨m, fun i => E (z i), I, ((E (e : Localization.AtPrime 𝔮) : localizationAt A 𝔮) : K), hI, fun x => ?_, ?_,
    (isUnitIn_coe_iff _).2 (e.isUnit.map E), ?_⟩
  · have hr : Ideal.span (Set.range fun i => E (z i)) = (Ideal.span (Set.range z)).map E := by
      rw [Ideal.map_span, ← Set.range_comp]; rfl
    rw [hr, Ideal.mem_map_of_equiv]
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨(E y).2, fun hu => (hz y).1 hy ?_⟩
      have h1 := ((isUnitIn_coe_iff _).1 hu).map E.symm
      rwa [E.symm_apply_apply] at h1
    · rintro ⟨-, hx⟩
      refine ⟨E.symm x, (hz _).2 fun hu => hx ((isUnitIn_coe_iff x).2 ?_), E.apply_symm_apply x⟩
      have h1 := hu.map E
      rwa [E.apply_symm_apply] at h1
  · rw [← ringKrullDim_eq_of_ringEquiv E]; exact hdim
  · rw [← hE ϖ, hϖ]
    simp only [map_mul, map_prod, Subalgebra.coe_mul, SubmonoidClass.coe_finsetProd]

end Desingularization.SemistableReduction.LevelIdeals
