import Foliation.Curves.GaloisCharts.GaloisChartFields

open AlgebraicGeometry CategoryTheory

universe u

set_option linter.style.haveILetI false

namespace Foliation.Curves.GaloisCharts

open Statement CompleteModels

section Away
variable (k : Type u) [Field k] {L : Type u} [Field L] [Algebra k L] (E : Subalgebra k L)

theorem le_awaySubalgebra (h : L) : E ≤ awaySubalgebra k E h :=
  fun _ hx => Algebra.subset_adjoin (Set.mem_insert_of_mem _ hx)

theorem inv_mem_awaySubalgebra (h : L) : h⁻¹ ∈ awaySubalgebra k E h := Algebra.subset_adjoin (Set.mem_insert _ _)

theorem exists_mul_pow_eq_of_mem_awaySubalgebra (f : E) (hh : (f : L) ≠ 0) {z : L} (hz : z ∈ awaySubalgebra k E (f : L)) :
    ∃ a ∈ E, ∃ n : ℕ, z * (f : L) ^ n = a := by
  set h : L := (f : L) with hdef
  have hE : h ∈ E := f.2
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | hx
    · exact ⟨1, E.one_mem, 1, by simp [hh]⟩
    · exact ⟨x, hx, 0, by simp⟩
  | algebraMap c => exact ⟨algebraMap k L c, E.algebraMap_mem c, 0, by simp⟩
  | add x y _ _ h1 h2 =>
    obtain ⟨a1, ha1, n1, e1⟩ := h1
    obtain ⟨a2, ha2, n2, e2⟩ := h2
    refine ⟨a1 * h ^ n2 + a2 * h ^ n1, add_mem (mul_mem ha1 ?_) (mul_mem ha2 ?_), n1 + n2, ?_⟩
    · exact pow_mem hE _
    · exact pow_mem hE _
    · rw [← e1, ← e2]; ring
  | mul x y _ _ h1 h2 =>
    obtain ⟨a1, ha1, n1, e1⟩ := h1
    obtain ⟨a2, ha2, n2, e2⟩ := h2
    refine ⟨a1 * a2, mul_mem ha1 ha2, n1 + n2, ?_⟩
    rw [← e1, ← e2]; ring

noncomputable abbrev algebraAwaySub (f : E) : Algebra E (awaySubalgebra k E (f : L)) :=
  (Subalgebra.inclusion (le_awaySubalgebra k E (f : L))).toRingHom.toAlgebra

theorem isLocalization_awaySubalgebra (f : E) (hf : (f : L) ≠ 0) :
    letI := algebraAwaySub k E f
    IsLocalization.Away f (awaySubalgebra k E (f : L)) := by
  letI := algebraAwaySub k E f
  have hinj : Function.Injective (algebraMap E (awaySubalgebra k E (f : L))) := by
    intro a b h
    have h2 : ((algebraMap E (awaySubalgebra k E (f : L)) a : awaySubalgebra k E (f : L)) : L) =
      ((algebraMap E (awaySubalgebra k E (f : L)) b : awaySubalgebra k E (f : L)) : L) := congrArg Subtype.val h
    exact Subtype.val_injective h2
  refine (isLocalization_iff _ _).2 ⟨?_, ?_, ?_⟩
  · rintro ⟨_, n, rfl⟩
    rw [map_pow]
    refine IsUnit.pow n (IsUnit.of_mul_eq_one
      (⟨(f : L)⁻¹, inv_mem_awaySubalgebra k E (f : L)⟩ : awaySubalgebra k E (f : L)) (Subtype.ext ?_))
    show (f : L) * (f : L)⁻¹ = 1
    exact mul_inv_cancel₀ hf
  · rintro ⟨z, hz⟩
    obtain ⟨a, ha, n, e⟩ := exists_mul_pow_eq_of_mem_awaySubalgebra k E f hf hz
    refine ⟨(⟨a, ha⟩, ⟨f ^ n, n, rfl⟩), Subtype.ext ?_⟩
    show z * ((f ^ n : E) : L) = a
    push_cast
    exact e
  · intro x y h
    exact ⟨1, by rw [hinj h]⟩

theorem hasFractionField_awaySubalgebra (hE : HasFractionField k E) (h : L) : HasFractionField k (awaySubalgebra k E h) := fun x => by
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hE x
  exact ⟨a, le_awaySubalgebra k E h ha, b, le_awaySubalgebra k E h hb, hb0, rfl⟩

theorem smooth_awaySubalgebra (hE : Algebra.Smooth k E) (f : E) (hf : (f : L) ≠ 0) :
    Algebra.Smooth k (awaySubalgebra k E (f : L)) := by
  letI := algebraAwaySub k E f
  haveI := isLocalization_awaySubalgebra k E f hf
  haveI : Algebra.Smooth E (awaySubalgebra k E (f : L)) := Algebra.Smooth.of_isLocalization_Away f
  haveI : IsScalarTower k E (awaySubalgebra k E (f : L)) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact Algebra.Smooth.comp k E _

theorem subalgebra_fg_of_smooth (S : Subalgebra k L) (hS : Algebra.Smooth k S) : S.FG :=
  (Subalgebra.fg_iff_finiteType S).2 inferInstance

theorem localizationSet_awaySubalgebra (f : E) (hf : (f : L) ≠ 0) (Q : Ideal (awaySubalgebra k E (f : L))) (hQ : Q.IsPrime) :
    letI := algebraAwaySub k E f
    localizationSet k (awaySubalgebra k E (f : L)) Q = localizationSet k E (Q.comap (algebraMap E (awaySubalgebra k E (f : L)))) := by
  letI := algebraAwaySub k E f
  let F : awaySubalgebra k E (f : L) := ⟨(f : L), le_awaySubalgebra k E _ f.2⟩
  have hfQ : F ∉ Q := by
    intro hm
    apply hQ.ne_top
    rw [Ideal.eq_top_iff_one]
    have : F * ⟨(f : L)⁻¹, inv_mem_awaySubalgebra k E _⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hf)
    rw [← this]; exact Q.mul_mem_right _ hm
  have h0 : ∀ b : awaySubalgebra k E (f : L), b ∉ Q → (b : L) ≠ 0 := fun b hb h =>
    hb (by rw [show b = 0 from Subtype.ext h]; exact Q.zero_mem)
  ext z; constructor
  · rintro ⟨a, b, hb, rfl⟩
    obtain ⟨a', ha', n1, e1⟩ := exists_mul_pow_eq_of_mem_awaySubalgebra k E f hf a.2
    obtain ⟨b', hb', n2, e2⟩ := exists_mul_pow_eq_of_mem_awaySubalgebra k E f hf b.2
    have hmem : algebraMap E (awaySubalgebra k E (f : L)) (⟨b', hb'⟩ * f ^ n1) = b * F ^ (n2 + n1) := Subtype.ext (by
      show b' * (f : L) ^ n1 = (b : L) * (f : L) ^ (n2 + n1)
      rw [← e2]; ring)
    refine ⟨⟨a', ha'⟩ * f ^ n2, ⟨b', hb'⟩ * f ^ n1, ?_, ?_⟩
    · rw [Ideal.mem_comap, hmem]
      intro hm
      rcases hQ.mem_or_mem hm with h1 | h1
      · exact hb h1
      · exact hfQ (hQ.mem_of_pow_mem _ h1)
    · have hb0 := h0 b hb
      have hbb : ((⟨b', hb'⟩ * f ^ n1 : E) : L) ≠ 0 := by
        push_cast; rw [← e2]
        exact mul_ne_zero (mul_ne_zero hb0 (pow_ne_zero _ hf)) (pow_ne_zero _ hf)
      rw [div_eq_div_iff hb0 hbb]
      push_cast
      rw [← e1, ← e2]; ring
  · rintro ⟨a, b, hb, rfl⟩
    exact ⟨algebraMap E _ a, algebraMap E _ b, hb, rfl⟩

theorem isLocalRingOfPiece_of_awaySubalgebra (f : E) (hf : (f : L) ≠ 0) (O : Subalgebra k L)
    (h : IsLocalRingOfPiece k (awaySubalgebra k E (f : L)) O) : IsLocalRingOfPiece k E O := by
  letI := algebraAwaySub k E f
  obtain ⟨Q, hQ, hO⟩ := h
  haveI := hQ
  exact ⟨_, inferInstance, hO.trans (localizationSet_awaySubalgebra k E f hf Q hQ)⟩

theorem isLocalRingOfPiece_awaySubalgebra (f : E) (hf : (f : L) ≠ 0) (P : Ideal E) (hP : P.IsPrime) (hfP : f ∉ P)
    (O : Subalgebra k L) (hO : (O : Set L) = localizationSet k E P) : IsLocalRingOfPiece k (awaySubalgebra k E (f : L)) O := by
  letI := algebraAwaySub k E f
  haveI := isLocalization_awaySubalgebra k E f hf
  have hd : Disjoint (Submonoid.powers f : Set E) P := by
    rw [Set.disjoint_left]
    rintro _ ⟨n, rfl⟩ hm
    exact hfP (hP.mem_of_pow_mem n hm)
  have hQ := IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers f) (awaySubalgebra k E (f : L)) P hP hd
  refine ⟨P.map (algebraMap E _), hQ, ?_⟩
  have hcm : Ideal.comap (algebraMap E (awaySubalgebra k E (f : L))) (P.map (algebraMap E _)) = P :=
    IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers f) (awaySubalgebra k E (f : L)) hP hd
  rw [hO, localizationSet_awaySubalgebra k E f hf _ hQ, hcm]

end Away

section FF
variable (k : Type u) [Field k] {L : Type u} [Field L] [Algebra k L] (Bs : Subalgebra k L)

noncomputable def globalSectionsSpecEquiv : Γ(Spec (.of Bs), ⊤) ≃+* Bs :=
  (Scheme.ΓSpecIso (.of Bs)).commRingCatIsoToRingEquiv

theorem isFractionRing_of_hasFractionField (hF : HasFractionField k Bs) : IsFractionRing Bs L := by
  have hinj : Function.Injective (algebraMap Bs L) := Subtype.val_injective
  refine (isLocalization_iff _ _).2 ⟨?_, ?_, ?_⟩
  · intro ⟨d, hd⟩
    refine IsUnit.mk0 _ ?_
    intro h0
    exact (mem_nonZeroDivisors_iff_ne_zero.1 hd) (hinj (by rw [h0, map_zero]))
  · intro z
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hF z
    refine ⟨(⟨a, ha⟩, ⟨⟨b, hb⟩, mem_nonZeroDivisors_of_ne_zero ?_⟩), ?_⟩
    · intro h; exact hb0 (congrArg Subtype.val h)
    · show a / b * b = a
      rw [div_mul_cancel₀ _ hb0]
  · intro x y h
    exact ⟨1, by rw [hinj h]⟩

noncomputable def functionFieldSpecEquiv (hF : HasFractionField k Bs) : (Spec (.of Bs)).functionField ≃+* L :=
  haveI : Nonempty (⊤ : (Spec (.of Bs)).Opens) := ⟨⟨genericPoint _, trivial⟩⟩
  haveI := functionField_isFractionRing_of_isAffineOpen (Spec (.of Bs)) ⊤ (isAffineOpen_top _)
  haveI := isFractionRing_of_hasFractionField k Bs hF
  IsFractionRing.ringEquivOfRingEquiv (globalSectionsSpecEquiv k Bs)

theorem functionFieldSpecEquiv_germ (hF : HasFractionField k Bs) (d : Bs) :
    haveI : Nonempty (⊤ : (Spec (.of Bs)).Opens) := ⟨⟨genericPoint _, trivial⟩⟩
    functionFieldSpecEquiv k Bs hF ((Spec (.of Bs)).germToFunctionField ⊤ ((Scheme.ΓSpecIso (.of Bs)).inv d)) = (d : L) := by
  haveI : Nonempty (⊤ : (Spec (.of Bs)).Opens) := ⟨⟨genericPoint _, trivial⟩⟩
  haveI := functionField_isFractionRing_of_isAffineOpen (Spec (.of Bs)) ⊤ (isAffineOpen_top _)
  haveI := isFractionRing_of_hasFractionField k Bs hF
  have := IsFractionRing.ringEquivOfRingEquiv_algebraMap (K := (Spec (.of Bs)).functionField) (L := L)
    (globalSectionsSpecEquiv k Bs) ((Scheme.ΓSpecIso (.of Bs)).inv d)
  refine this.trans ?_
  show ((globalSectionsSpecEquiv k Bs ((Scheme.ΓSpecIso (.of Bs)).inv d) : Bs) : L) = d
  congr 1
  change (Scheme.ΓSpecIso (.of Bs)).hom ((Scheme.ΓSpecIso (.of Bs)).inv d) = d
  simp

noncomputable def toFunctionFieldSpec (hF : HasFractionField k Bs) : L ≃+* (Spec (.of Bs)).functionField := (functionFieldSpecEquiv k Bs hF).symm

theorem toFunctionFieldSpec_coe (hF : HasFractionField k Bs) (b : Bs) :
    letI := specFunctionFieldAlgebra Bs
    toFunctionFieldSpec k Bs hF (b : L) = algebraMap Bs (Spec (.of Bs)).functionField b := by
  letI := specFunctionFieldAlgebra Bs
  haveI : Nonempty (⊤ : (Spec (.of Bs)).Opens) := ⟨⟨genericPoint _, trivial⟩⟩
  rw [toFunctionFieldSpec, RingEquiv.symm_apply_eq, ← functionFieldSpecEquiv_germ k Bs hF b]
  rfl

theorem toFunctionFieldSpec_algebraMap (hF : HasFractionField k Bs) (c : k) :
    letI := specFunctionFieldAlgebra Bs
    letI := specFunctionFieldKAlgebra k Bs
    toFunctionFieldSpec k Bs hF (algebraMap k L c) = algebraMap k (Spec (.of Bs)).functionField c := by
  letI := specFunctionFieldAlgebra Bs
  letI := specFunctionFieldKAlgebra k Bs
  have := toFunctionFieldSpec_coe k Bs hF (algebraMap k Bs c)
  rw [Subalgebra.coe_algebraMap] at this
  rw [this]
  rfl

end FF

section Der

theorem exists_derivation_extend_of_isAlgebraic (k K L : Type u) [Field k] [Field K] [Algebra k K] [Field L] [Algebra K L] [Algebra k L]
    [IsScalarTower k K L] [CharZero K] [Algebra.IsAlgebraic K L] (D : Derivation k K K) :
    ∃ D' : Derivation k L L, ∀ c : K, D' (algebraMap K L c) = algebraMap K L (D c) := by
  obtain ⟨D', hD', -⟩ := Algebra.derivationExtendsUniquelyAlgebraic k K L L ((Algebra.linearMap K L).compDer D)
  refine ⟨D', fun c => ?_⟩
  have := congrArg (fun E : Derivation k K L => E c) hD'
  simpa using this

variable (k : Type u) [Field k] {L F : Type u} [Field L] [Field F] [Algebra k L] [Algebra k F]

noncomputable def transportDerivation (e : L ≃+* F) (he : ∀ c : k, e (algebraMap k L c) = algebraMap k F c)
    (d : Derivation k L L) : Derivation k F F :=
  Derivation.mk'
    { toFun := fun x => e (d (e.symm x))
      map_add' := fun x y => by simp
      map_smul' := fun c x => by
        have h1 : e.symm (algebraMap k F c) = algebraMap k L c := by
          rw [← he c, RingEquiv.symm_apply_apply]
        simp only [Algebra.smul_def, map_mul, RingHom.id_apply, h1]
        rw [← Algebra.smul_def, d.map_smul, Algebra.smul_def, map_mul, he] }
    (fun x y => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, Derivation.leibniz, smul_eq_mul, map_add,
        RingEquiv.apply_symm_apply])

theorem transportDerivation_apply (e : L ≃+* F) (he : ∀ c : k, e (algebraMap k L c) = algebraMap k F c)
    (d : Derivation k L L) (x : L) : transportDerivation k e he d (e x) = e (d x) := by
  simp [transportDerivation]

theorem generatesSaturation_transportDerivation {A : Type u} [CommRing A] [Algebra k A] [Algebra A L] [Algebra A F]
    (e : L ≃+* F) (he : ∀ a : A, e (algebraMap A L a) = algebraMap A F a)
    (D1 : Derivation k L L) (D2 : Derivation k F F) (u : L) (hu : u ≠ 0)
    (hD : ∀ x, D2 (e x) = e (u * D1 x))
    (θ : Derivation k A A) (h : GeneratesSaturation D1 θ) : GeneratesSaturation D2 θ := by
  intro η
  rw [← h η]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨e.symm c * u, fun a => ?_⟩
    have := hc a
    rw [← he, ← he, hD] at this
    apply e.injective
    rw [this, map_mul, map_mul, map_mul, RingEquiv.apply_symm_apply]
    ring
  · rintro ⟨c, hc⟩
    refine ⟨e (c * u⁻¹), fun a => ?_⟩
    rw [← he, ← he, hD, hc a, ← map_mul]
    congr 1
    field_simp

end Der

end Foliation.Curves.GaloisCharts
