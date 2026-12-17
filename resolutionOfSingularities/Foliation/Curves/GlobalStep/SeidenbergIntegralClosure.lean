import Mathlib
import Foliation.Curves.GlobalStep.RootExtensionIntegralClosure
import Foliation.Curves.GlobalStep.PhiNonnegOnNormalisation
import Foliation.Statement.LogCanonicalModification

namespace Foliation.Curves.GlobalStep
open Statement.CompleteModels

universe u

theorem fractionField_eq_top_of_base_and_generators {k K L : Type*} [Field k] [Field K] [Field L] [Algebra k L] [Algebra K L]
    (S : Subalgebra k L) (gens : Set L)
    (hK : ∀ c : K, ∃ a ∈ S, ∃ b ∈ S, b ≠ 0 ∧ algebraMap K L c = a / b)
    (hg : ∀ z ∈ gens, ∃ a ∈ S, ∃ b ∈ S, b ≠ 0 ∧ z = a / b)
    (htop : IntermediateField.adjoin K gens = ⊤) :
    ∀ x : L, ∃ a ∈ S, ∃ b ∈ S, b ≠ 0 ∧ x = a / b := by
  let T : IntermediateField K L :=
    { carrier := {x | ∃ a ∈ S, ∃ b ∈ S, b ≠ 0 ∧ x = a / b}
      mul_mem' := by
        rintro _ _ ⟨a, ha, b, hb, hb0, rfl⟩ ⟨c, hc, d, hd, hd0, rfl⟩
        exact ⟨a * c, S.mul_mem ha hc, b * d, S.mul_mem hb hd, mul_ne_zero hb0 hd0, by rw [div_mul_div_comm]⟩
      one_mem' := ⟨1, S.one_mem, 1, S.one_mem, one_ne_zero, by simp⟩
      add_mem' := by
        rintro _ _ ⟨a, ha, b, hb, hb0, rfl⟩ ⟨c, hc, d, hd, hd0, rfl⟩
        exact ⟨a * d + b * c, S.add_mem (S.mul_mem ha hd) (S.mul_mem hb hc), b * d, S.mul_mem hb hd,
          mul_ne_zero hb0 hd0, by rw [div_add_div _ _ hb0 hd0]⟩
      zero_mem' := ⟨0, S.zero_mem, 1, S.one_mem, one_ne_zero, by simp⟩
      algebraMap_mem' := fun c => hK c
      inv_mem' := by
        rintro _ ⟨a, ha, b, hb, hb0, rfl⟩
        by_cases ha0 : a = 0
        · exact ⟨0, S.zero_mem, 1, S.one_mem, one_ne_zero, by simp [ha0]⟩
        · exact ⟨b, hb, a, ha, ha0, by rw [inv_div]⟩ }
  have hle : IntermediateField.adjoin K gens ≤ T := IntermediateField.adjoin_le_iff.2 hg
  intro x
  have : x ∈ T := hle (htop ▸ IntermediateField.mem_top)
  exact this

theorem isIntegral_of_subring_le {L : Type*} [Field L] {S T : Subring L} (h : S ≤ T) {x : L}
    (hx : IsIntegral S x) : IsIntegral T x :=
  IsIntegral.map_of_comp_eq (Subring.inclusion h) (RingHom.id L) rfl hx

theorem derivation_mem_of_isIntegral_seidenberg {k L : Type u} [Field k] [CharZero k] [Field L] [Algebra k L]
    (O : Subalgebra k L) (hOn : IsNoetherianRing O) {n : ℕ} (y : Fin n → L)
    (hfrac : ∀ x : L, ∃ a ∈ Algebra.adjoin k ((O : Set L) ∪ Set.range y),
      ∃ b ∈ Algebra.adjoin k ((O : Set L) ∪ Set.range y), b ≠ 0 ∧ x = a / b)
    (θ : Derivation k L L) (hθ : ∀ a ∈ O, θ a ∈ O) (hy : ∀ j, ∃ c ∈ O, θ (y j) = y j * c)
    (E' : Subalgebra k L) (hOE : O ≤ E') (hyE : ∀ j, y j ∈ E')
    (hE' : ∀ x : L, IsIntegral E' x → x ∈ E') (x : L) (hx : IsIntegral O x) : θ x ∈ E' := by
  let C : Subalgebra O L := Algebra.adjoin O (Set.range y)
  have hOC : ∀ z ∈ O, z ∈ C := fun z hz => C.algebraMap_mem (⟨z, hz⟩ : O)
  have hyC : ∀ j, y j ∈ C := fun j => Algebra.subset_adjoin ⟨j, rfl⟩
  have hθC : ∀ z ∈ C, θ z ∈ C := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem z hz =>
      obtain ⟨j, rfl⟩ := hz
      obtain ⟨c, hc, e⟩ := hy j
      rw [e]; exact C.mul_mem (hyC j) (hOC c hc)
    | algebraMap o => exact hOC _ (hθ _ o.2)
    | add y z _ _ hy hz => rw [map_add]; exact C.add_mem hy hz
    | mul y z hy' hz' hy hz =>
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact C.add_mem (C.mul_mem hy' hz) (C.mul_mem hz' hy)
  have : Algebra.FiniteType O C := by
    rw [← Subalgebra.fg_iff_finiteType]
    exact ⟨(Set.finite_range y).toFinset, by simp [C]⟩
  have : IsNoetherianRing C := Algebra.FiniteType.isNoetherianRing O C
  let : Algebra ℚ C := ((algebraMap O C).comp ((algebraMap k O).comp (algebraMap ℚ k))).toAlgebra
  have : FaithfulSMul C L :=
    (faithfulSMul_iff_algebraMap_injective C L).mpr Subtype.val_injective
  have hsub : ∀ a ∈ Algebra.adjoin k ((O : Set L) ∪ Set.range y), a ∈ C := by
    intro a ha
    have hle : Algebra.adjoin k ((O : Set L) ∪ Set.range y) ≤ C.restrictScalars k := by
      rw [Algebra.adjoin_le_iff]
      rintro z (hz | ⟨j, rfl⟩)
      · exact hOC z hz
      · exact hyC j
    exact hle ha
  have : IsFractionRing C L := IsFractionRing.of_field C L (fun z => by
    obtain ⟨a, ha, b, hb, -, rfl⟩ := hfrac z
    exact ⟨⟨a, hsub a ha⟩, ⟨b, hsub b hb⟩, rfl⟩)
  letI aOC : Algebra O C := C.algebra
  letI aCL : Algebra C L := C.toAlgebra
  letI aOL : Algebra O L := O.toAlgebra
  letI : @IsScalarTower O C L aOC.toSMul aCL.toSMul aOL.toSMul :=
    @IsScalarTower.of_algebraMap_eq O C L O.toCommSemiring C.toCommSemiring inferInstance
      aOC aCL aOL (fun _ => rfl)
  have hxC : x ∈ integralClosure C L := IsIntegral.tower_top hx
  have hθx : IsIntegral C (θ x) :=
    Algebra.seidenbergDerivationIntegralClosure.{u, u, u}.1 k C L θ (fun a => ⟨⟨θ a, hθC a a.2⟩, rfl⟩) x hxC

  let E'' : Subalgebra O L := { E'.toSubring with algebraMap_mem' := fun o => hOE o.2 }
  have hCE : C ≤ E'' := by
    rw [Algebra.adjoin_le_iff]; rintro _ ⟨j, rfl⟩; exact hyE j
  apply hE'
  exact IsIntegral.map_of_comp_eq (R := C) (T := E') (Subalgebra.inclusion (hCE.trans le_rfl) |>.toRingHom |>.comp
    (RingHom.id C) |> fun f => (⟨⟨⟨fun c => ⟨(c : L), hCE c.2⟩, rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩ : C →+* E'))
    (RingHom.id L) rfl hθx

theorem logDer_mem_of_uniformizer_logDer_mem {k L : Type*} [Field k] [CharZero k] [Field L] [Algebra k L] (θ : Derivation k L L)
    (E' : Subalgebra k L) (μ : AddValuation L (WithTop ℤ)) (hμ : IsNormalizedValuationOf μ (E' : Set L))
    (hθ : ∀ x ∈ E', θ x ∈ E') (s : L) (e : ℕ) (he : 0 < e) (hs : μ s = ((e : ℤ) : WithTop ℤ))
    (hsθ : θ s * s⁻¹ ∈ E') (f : L) (hf : f ≠ 0) : θ f * f⁻¹ ∈ E' := by
  have hSmem : ∀ z, z ∈ E' ↔ 0 ≤ μ z := fun z => by rw [← SetLike.mem_coe, ← hμ.1]; rfl
  have hs0 : s ≠ 0 := by intro h; rw [h, AddValuation.map_zero] at hs; exact WithTop.top_ne_coe hs
  obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.mp ((μ.ne_top_iff).mpr hf)
  set p := b.toNat
  set q := (-b).toNat
  have hpq : (p : ℤ) - q = b := by omega
  set g := f ^ e * s ^ q / s ^ p with hg
  have hg0 : g ≠ 0 := div_ne_zero (mul_ne_zero (pow_ne_zero _ hf) (pow_ne_zero _ hs0)) (pow_ne_zero _ hs0)
  have hμg : μ g = 0 := by
    rw [hg, AddValuation.map_div, AddValuation.map_mul, AddValuation.map_pow, AddValuation.map_pow,
      AddValuation.map_pow, ← hb, hs]
    have e' : (((e • b + q • (e : ℤ) - p • (e : ℤ) : ℤ)) : WithTop ℤ) = 0 := by
      rw [WithTop.coe_eq_zero]; simp only [nsmul_eq_mul]; rw [← hpq]; ring
    rw [← e']
    simp only [WithTop.LinearOrderedAddCommGroup.coe_sub, WithTop.coe_add, WithTop.coe_nsmul]
  have hgS : g ∈ E' := (hSmem g).mpr hμg.ge
  have hginvS : g⁻¹ ∈ E' := (hSmem _).mpr (by rw [AddValuation.map_inv, hμg, neg_zero])
  have hℓg : θ g * g⁻¹ ∈ E' := E'.mul_mem (hθ g hgS) hginvS
  have hkey : (e : L) * (θ f * f⁻¹) = θ g * g⁻¹ + ((p : L) - q) * (θ s * s⁻¹) := by
    rw [hg, derivation_logDer_div θ (mul_ne_zero (pow_ne_zero _ hf) (pow_ne_zero _ hs0)) (pow_ne_zero _ hs0),
      derivation_logDer_mul θ (pow_ne_zero _ hf) (pow_ne_zero _ hs0), derivation_logDer_pow θ hf, derivation_logDer_pow θ hs0,
      derivation_logDer_pow θ hs0]
    ring
  have hnat : ∀ n : ℕ, (n : L) ∈ E' := fun n => by
    have := E'.algebraMap_mem (n : k); rwa [map_natCast] at this
  have haℓ : (e : L) * (θ f * f⁻¹) ∈ E' := by
    rw [hkey]
    exact E'.add_mem hℓg (E'.mul_mem (E'.sub_mem (hnat p) (hnat q)) hsθ)
  have hak : (e : k) ≠ 0 := by exact_mod_cast he.ne'
  have := E'.mul_mem (E'.algebraMap_mem ((e : k)⁻¹)) haℓ
  rwa [map_inv₀, map_natCast, ← mul_assoc, inv_mul_cancel₀ (by
    rw [← map_natCast (algebraMap k L)]; exact (map_ne_zero _).mpr hak), one_mul] at this

end Foliation.Curves.GlobalStep
