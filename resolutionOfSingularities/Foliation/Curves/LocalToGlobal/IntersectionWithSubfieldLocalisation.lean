import Foliation.Curves.LocalToGlobal.IntersectionWithSubfield

universe u

namespace Foliation.Curves.LocalToGlobal

open IsLocalRing Polynomial

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

section Step2

variable {K : IntermediateField k E} {Kt Kp : IntermediateField K E} (hle : Kp ≤ Kt)
  (St : Subalgebra k E)

noncomputable def galoisImage (σ : Kt ≃ₐ[K] Kt) (x : E) : E := by
  classical exact if h : x ∈ Kt then ((σ ⟨x, h⟩ : Kt) : E) else x

theorem galoisImage_mem (σ : Kt ≃ₐ[K] Kt) {x : E} (hx : x ∈ Kt) : galoisImage σ x ∈ Kt := by
  unfold galoisImage; rw [dif_pos hx]; exact (σ ⟨x, hx⟩).2

theorem galoisImage_coe (σ : Kt ≃ₐ[K] Kt) (y : Kt) : galoisImage σ (y : E) = ((σ y : Kt) : E) := by
  unfold galoisImage; rw [dif_pos y.2]

theorem galoisImage_mul (σ : Kt ≃ₐ[K] Kt) {x y : E} (hx : x ∈ Kt) (hy : y ∈ Kt) : galoisImage σ (x * y) = galoisImage σ x * galoisImage σ y := by
  have := galoisImage_coe σ (⟨x, hx⟩ * ⟨y, hy⟩)
  rw [_root_.map_mul] at this
  rw [show x * y = ((⟨x, hx⟩ * ⟨y, hy⟩ : Kt) : E) from rfl, this, galoisImage_coe σ ⟨x, hx⟩, galoisImage_coe σ ⟨y, hy⟩]
  rfl

theorem galoisImage_prod (σ : Kt ≃ₐ[K] Kt) {ι : Type*} (s : Finset ι) (f : ι → E) (hf : ∀ i, f i ∈ Kt) :
    galoisImage σ (∏ i ∈ s, f i) = ∏ i ∈ s, galoisImage σ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; rw [show (1 : E) = ((1 : Kt) : E) from rfl, galoisImage_coe, _root_.map_one]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, galoisImage_mul σ (hf i) (prod_mem fun j _ => hf j), ih]

theorem galoisImage_galoisImage (σ τ : Kt ≃ₐ[K] Kt) {x : E} (hx : x ∈ Kt) : galoisImage σ (galoisImage τ x) = galoisImage (σ * τ) x := by
  rw [show x = ((⟨x, hx⟩ : Kt) : E) from rfl, galoisImage_coe, galoisImage_coe, galoisImage_coe, AlgEquiv.mul_apply]

theorem isIntegral_galoisImage (R1 : Subalgebra k E) (hR1 : ∀ r ∈ R1, r ∈ K) (σ : Kt ≃ₐ[K] Kt) {x : E} (hx : x ∈ Kt)
    (hi : IsIntegral R1 x) : IsIntegral R1 (galoisImage σ x) := by
  obtain ⟨p, hp, hpx⟩ := hi
  refine ⟨p, hp, ?_⟩
  let ψ : R1 →+* Kt :=
    { toFun := fun r => ⟨r, Kt.algebraMap_mem ⟨r, hR1 r r.2⟩⟩
      map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hval : ∀ y : Kt, p.eval₂ (algebraMap R1 E) (y : E) = ((p.eval₂ ψ y : Kt) : E) := fun y =>
    (Polynomial.hom_eval₂ p ψ Kt.val.toRingHom y).symm
  have hσψ : (σ.toRingHom).comp ψ = ψ := RingHom.ext fun r => by
    have := σ.commutes ⟨r, hR1 r r.2⟩
    exact this
  have h0 : p.eval₂ ψ ⟨x, hx⟩ = 0 := by
    apply Subtype.ext; rw [← hval]; exact hpx
  have h1 : p.eval₂ ψ (σ ⟨x, hx⟩) = 0 := by
    have := Polynomial.hom_eval₂ p ψ σ.toRingHom ⟨x, hx⟩
    rw [hσψ, h0, _root_.map_zero] at this
    exact this.symm
  rw [show galoisImage σ x = ((σ ⟨x, hx⟩ : Kt) : E) from galoisImage_coe σ ⟨x, hx⟩, hval, h1]
  rfl

include hle in

theorem exists_integral_fraction_in_subfield [FiniteDimensional K Kt] [IsGalois K Kt] [IsLocalRing St] (hStKt : ∀ x ∈ St, x ∈ Kt)
    (R1 : Subalgebra k E) (hR1K : ∀ r ∈ R1, r ∈ K)
    (hCS : ∀ x ∈ Kt, IsIntegral R1 x → x ∈ St)
    (hdag : ∀ z ∈ St, ∃ a b : E, a ∈ Kt ∧ IsIntegral R1 a ∧ b ∈ Kt ∧ IsIntegral R1 b ∧ b ≠ 0 ∧ b⁻¹ ∈ St ∧
      z = a / b) :
    ∀ z ∈ St, z ∈ Kp → ∃ a b : E, a ∈ Kp ∧ IsIntegral R1 a ∧ b ∈ Kp ∧ IsIntegral R1 b ∧ b ≠ 0 ∧ b⁻¹ ∈ St ∧
      z = a / b := by
  classical
  intro z hz hzp
  obtain ⟨a, b, haK, ha, hbK, hb, hb0, hbi, rfl⟩ := hdag z hz
  set H := (IntermediateField.restrict hle).fixingSubgroup
  have hfix : ∀ σ ∈ H, ∀ y ∈ Kp, galoisImage σ y = y := by
    intro σ hσ y hy
    rw [show y = ((⟨y, hle hy⟩ : Kt) : E) from rfl, galoisImage_coe]
    exact congrArg Subtype.val ((IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ _
      ((IntermediateField.mem_restrict hle _).2 hy))

  let C : Subalgebra k E := (integralClosure R1 E).restrictScalars k ⊓ (Kt.restrictScalars k).toSubalgebra
  have hmemC : ∀ x, x ∈ C ↔ x ∈ Kt ∧ IsIntegral R1 x := fun x => ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
  have hgalC : ∀ σ : Kt ≃ₐ[K] Kt, ∀ x ∈ C, galoisImage σ x ∈ C := fun σ x hx =>
    (hmemC _).2 ⟨galoisImage_mem σ ((hmemC x).1 hx).1, isIntegral_galoisImage R1 hR1K σ ((hmemC x).1 hx).1 ((hmemC x).1 hx).2⟩
  let φ : ∀ σ : Kt ≃ₐ[K] Kt, C →+* St := fun σ =>
    { toFun := fun c => ⟨galoisImage σ c, hCS _ ((hmemC _).1 (hgalC σ c c.2)).1 ((hmemC _).1 (hgalC σ c c.2)).2⟩
      map_one' := Subtype.ext (by
        show galoisImage σ 1 = 1
        rw [show (1 : E) = ((1 : Kt) : E) from rfl, galoisImage_coe, _root_.map_one])
      map_mul' := fun x y => Subtype.ext (galoisImage_mul σ ((hmemC _).1 x.2).1 ((hmemC _).1 y.2).1)
      map_zero' := Subtype.ext (by
        show galoisImage σ 0 = 0
        rw [show (0 : E) = ((0 : Kt) : E) from rfl, galoisImage_coe, _root_.map_zero])
      map_add' := fun x y => Subtype.ext (by
        show galoisImage σ ((x : E) + y) = galoisImage σ x + galoisImage σ y
        rw [show (x : E) + y = ((⟨x, ((hmemC _).1 x.2).1⟩ + ⟨y, ((hmemC _).1 y.2).1⟩ : Kt) : E) from rfl,
          galoisImage_coe, _root_.map_add, galoisImage_coe σ ⟨x, _⟩, galoisImage_coe σ ⟨y, _⟩]; rfl) }
  let Qs : H → Ideal C := fun σ => (maximalIdeal St).comap (φ σ)
  have hQprime : ∀ σ : H, (Qs σ).IsPrime := fun σ => Ideal.comap_isPrime _ _

  let Iz : Ideal C :=
    { carrier := {d | (d : E) * (a / b) ∈ C}
      add_mem' := fun {x y} hx hy => by
        show ((x : E) + y) * (a / b) ∈ C; rw [add_mul]; exact C.add_mem hx hy
      zero_mem' := by show (0 : E) * (a / b) ∈ C; rw [zero_mul]; exact C.zero_mem
      smul_mem' := fun c x hx => by
        show ((c : E) * x) * (a / b) ∈ C; rw [mul_assoc]; exact C.mul_mem c.2 hx }
  have hbC : b ∈ C := (hmemC b).2 ⟨hbK, hb⟩
  have hnot : ∀ σ : H, ¬ Iz ≤ Qs σ := by
    intro σ hle'
    set τ : Kt ≃ₐ[K] Kt := (σ : Kt ≃ₐ[K] Kt)⁻¹
    have heC : galoisImage τ b ∈ C := hgalC τ b hbC
    have heI : (⟨galoisImage τ b, heC⟩ : C) ∈ Iz := by
      show galoisImage τ b * (a / b) ∈ C
      have hzK : a / b ∈ Kt := hStKt _ hz
      have : galoisImage τ b * (a / b) = galoisImage τ (b * (a / b)) := by
        rw [galoisImage_mul τ hbK hzK, hfix τ (H.inv_mem σ.2) _ hzp]
      rw [this, show b * (a / b) = a by field_simp]
      exact hgalC τ a ((hmemC a).2 ⟨haK, ha⟩)
    have hQ := hle' heI
    have hgg : galoisImage (σ : Kt ≃ₐ[K] Kt) (galoisImage τ b) = b := by
      rw [galoisImage_galoisImage _ _ hbK, mul_inv_cancel]
      rw [show b = ((⟨b, hbK⟩ : Kt) : E) from rfl, galoisImage_coe]; rfl
    have hmem : (⟨b, hCS b hbK hb⟩ : St) ∈ maximalIdeal St := by
      have : φ σ ⟨galoisImage τ b, heC⟩ = ⟨b, hCS b hbK hb⟩ := Subtype.ext hgg
      rw [← this]; exact hQ
    apply (mem_maximalIdeal _).1 hmem
    exact ⟨⟨⟨b, _⟩, ⟨b⁻¹, hbi⟩, Subtype.ext (mul_inv_cancel₀ hb0), Subtype.ext (inv_mul_cancel₀ hb0)⟩, rfl⟩

  have havoid : ¬ ((Iz : Set C) ⊆ ⋃ σ ∈ (↑(Finset.univ : Finset H) : Set H), (Qs σ : Set C)) := by
    intro hsub
    obtain ⟨σ, -, hσ⟩ := (Ideal.subset_union_prime (s := Finset.univ) (f := Qs) (1 : H) (1 : H)
      (fun σ _ _ _ => hQprime σ)).1 hsub
    exact hnot σ hσ
  obtain ⟨d, hdI, hdQ⟩ := Set.not_subset.1 havoid
  simp only [Finset.coe_univ, Set.mem_univ, Set.iUnion_true, Set.mem_iUnion, not_exists] at hdQ
  have hdK : (d : E) ∈ Kt := ((hmemC _).1 d.2).1
  have hdint : IsIntegral R1 (d : E) := ((hmemC _).1 d.2).2

  set b' : E := ∏ σ : H, galoisImage (σ : Kt ≃ₐ[K] Kt) (d : E) with hb'
  have hunit : ∀ σ : H, galoisImage (σ : Kt ≃ₐ[K] Kt) (d : E) ≠ 0 ∧ (galoisImage (σ : Kt ≃ₐ[K] Kt) (d : E))⁻¹ ∈ St := by
    intro σ
    have hnm : φ σ d ∉ maximalIdeal St := hdQ σ
    rw [mem_maximalIdeal, mem_nonunits_iff, not_not] at hnm
    obtain ⟨⟨u, v, huv, hvu⟩, hu⟩ := hnm
    have hu' : (u : E) = galoisImage (σ : Kt ≃ₐ[K] Kt) (d : E) := congrArg Subtype.val hu
    have h1 : galoisImage (σ : Kt ≃ₐ[K] Kt) (d : E) * (v : E) = 1 := by rw [← hu']; exact congrArg Subtype.val huv
    have h0 : galoisImage (σ : Kt ≃ₐ[K] Kt) (d : E) ≠ 0 := by intro h; rw [h, zero_mul] at h1; exact zero_ne_one h1
    exact ⟨h0, by rw [← eq_inv_of_mul_eq_one_right h1]; exact v.2⟩
  have hb'0 : b' ≠ 0 := Finset.prod_ne_zero_iff.2 fun σ _ => (hunit σ).1
  have hb'i : b'⁻¹ ∈ St := by
    rw [hb', ← Finset.prod_inv_distrib]; exact prod_mem fun σ _ => (hunit σ).2
  have hb'int : IsIntegral R1 b' := IsIntegral.prod _ fun σ _ => isIntegral_galoisImage R1 hR1K _ hdK hdint
  have hb'Kt : b' ∈ Kt := prod_mem fun σ _ => galoisImage_mem _ hdK
  have hb'Kp : b' ∈ Kp := by
    have hfixed : (⟨b', hb'Kt⟩ : Kt) ∈ IntermediateField.fixedField H := by
      intro τ
      apply Subtype.ext
      show ((τ : Kt ≃ₐ[K] Kt) ⟨b', hb'Kt⟩ : E) = b'
      have hg : galoisImage (τ : Kt ≃ₐ[K] Kt) b' = b' := by
        rw [hb', galoisImage_prod _ _ _ (fun σ => galoisImage_mem _ hdK)]
        refine Fintype.prod_equiv (Equiv.mulLeft τ) _ _ (fun σ => ?_)
        simp only [Equiv.coe_mulLeft]
        rw [galoisImage_galoisImage _ _ hdK]; rfl
      exact (galoisImage_coe _ ⟨b', hb'Kt⟩).symm.trans hg
    rw [IsGalois.fixedField_fixingSubgroup] at hfixed
    exact (IntermediateField.mem_restrict hle _).1 hfixed

  have hsplit : b' = (d : E) * ∏ σ ∈ (Finset.univ.erase (1 : H)), galoisImage (σ : Kt ≃ₐ[K] Kt) (d : E) := by
    rw [hb', ← Finset.mul_prod_erase _ _ (Finset.mem_univ (1 : H))]
    congr 1
    rw [show (d : E) = ((⟨d, hdK⟩ : Kt) : E) from rfl, galoisImage_coe]; rfl
  refine ⟨a / b * b', b', mul_mem (by
      have : a / b = (⟨a / b, hStKt _ hz⟩ : Kt) := rfl
      exact hzp) hb'Kp, ?_, hb'Kp, hb'int, hb'0, hb'i, by field_simp⟩
  have : a / b * b' = ((d : E) * (a / b)) * ∏ σ ∈ (Finset.univ.erase (1 : H)), galoisImage (σ : Kt ≃ₐ[K] Kt) (d : E) := by
    rw [hsplit]; ring
  rw [this]
  exact IsIntegral.mul ((hmemC _).1 hdI).2 (IsIntegral.prod _ fun σ _ => isIntegral_galoisImage R1 hR1K _ hdK hdint)

end Step2

end Foliation.Curves.LocalToGlobal
