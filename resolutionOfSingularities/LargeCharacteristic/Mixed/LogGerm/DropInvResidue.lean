import LargeCharacteristic.Mixed.LogGerm.DropDefs
import LargeCharacteristic.Mixed.LogGerm.DropApprox

noncomputable section

universe u

open IsLocalRing

namespace LargeCharacteristic.Mixed

section DropInvResidue

variable {D : Type u} [CommRing D] [IsLocalRing D] {s m a : ℕ} (x : Fin m → D) (Y : Fin a → D)
  (e : Fin s → D) (N : ℕ) (nY : Fin a → ℕ) (nE : Fin s → ℕ)

private theorem logDropInvRes_e_eq (j : Fin s) :
    algebraMap D (logVertexAlgebra x Y e N nY nE) (e j) =
      logVertexE x Y e N nY nE j * logVertexT x Y e N nY nE ^ nE j := by
  apply Subtype.ext
  rw [Subalgebra.coe_algebraMap, Subalgebra.coe_mul, SubmonoidClass.coe_pow]
  show algebraMap D (Laurent D 1) (e j) =
    Laurent.monomial (fun _ => -(nE j : ℤ)) (e j) * Laurent.tau 0 ^ nE j
  rw [Laurent.monomial, Laurent.tau, Laurent.monomial, AddMonoidAlgebra.single_pow,
    AddMonoidAlgebra.single_mul_single, one_pow, mul_one, AddMonoidAlgebra.coe_algebraMap,
    Function.comp_apply]
  congr 1
  funext i
  fin_cases i
  simp

private theorem logDropInvRes_exists_const (f : logVertexAlgebra x Y e N nY nE) :
    ∃ c : D, f - algebraMap D (logVertexAlgebra x Y e N nY nE) c ∈
      logVertexIdeal x Y e N nY nE := by
  suffices h : ∃ c : D, Ideal.Quotient.mk (logVertexIdeal x Y e N nY nE) f =
      Ideal.Quotient.mk (logVertexIdeal x Y e N nY nE) (algebraMap D _ c) by
    obtain ⟨c, hc⟩ := h
    exact ⟨c, Ideal.Quotient.eq.1 hc⟩
  obtain ⟨f, hf⟩ := f
  refine Algebra.adjoin_induction (p := fun f hf => ∃ c : D,
      Ideal.Quotient.mk (logVertexIdeal x Y e N nY nE) ⟨f, hf⟩ =
        Ideal.Quotient.mk (logVertexIdeal x Y e N nY nE) (algebraMap D _ c)) ?_ ?_ ?_ ?_ hf
  · intro g hg
    refine ⟨0, ?_⟩
    rw [map_zero, map_zero, Ideal.Quotient.eq_zero_iff_mem]
    apply Ideal.mem_sup_right
    apply Ideal.subset_span
    rcases hg with ((hg | ⟨i, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩
    · rw [Set.mem_singleton_iff] at hg
      subst hg
      exact Or.inl (Or.inl (Or.inl rfl))
    · exact Or.inl (Or.inl (Or.inr ⟨i, rfl⟩))
    · exact Or.inl (Or.inr ⟨j, rfl⟩)
    · exact Or.inr ⟨j, rfl⟩
  · intro r
    exact ⟨r, rfl⟩
  · rintro f g hf hg ⟨c, hc⟩ ⟨c', hc'⟩
    refine ⟨c + c', ?_⟩
    rw [map_add, map_add, ← hc, ← hc']
    rfl
  · rintro f g hf hg ⟨c, hc⟩ ⟨c', hc'⟩
    refine ⟨c * c', ?_⟩
    rw [map_mul, map_mul, ← hc, ← hc']
    rfl

variable [(logVertexIdeal x Y e N nY nE).IsPrime]

def logDropInvResMap : D →+* logDropRing x Y e N nY nE :=
  (algebraMap (Localization.AtPrime (logVertexIdeal x Y e N nY nE))
      (logDropRing x Y e N nY nE)).comp
    ((algebraMap (logVertexAlgebra x Y e N nY nE)
        (Localization.AtPrime (logVertexIdeal x Y e N nY nE))).comp
      (algebraMap D (logVertexAlgebra x Y e N nY nE)))

theorem logDropInvResMap_apply (d : D) :
    logDropInvResMap x Y e N nY nE d =
      logDropMk x Y e N nY nE (algebraMap D (logVertexAlgebra x Y e N nY nE) d) := rfl

theorem logDropInvRes_rad_le :
    (Ideal.span (Set.range e)).radical ≤
      ((Ideal.span (Set.range (logDropFamily x Y e N nY nE
        (logVertexIdeal x Y e N nY nE)))).radical).comap (logDropInvResMap x Y e N nY nE) := by
  rw [Ideal.comap_radical]
  refine Ideal.radical_mono (Ideal.span_le.2 ?_)
  rintro _ ⟨j, rfl⟩
  rw [SetLike.mem_coe, Ideal.mem_comap, logDropInvResMap_apply, logDropInvRes_e_eq, logDropMk]
  simp only [map_mul, map_pow]
  refine Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨j.succ, ?_⟩)
  rw [logDropFamily, Fin.cons_succ]

private theorem logDropInvRes_not_isUnit {R : Type*} [CommRing R] [IsLocalRing R] {J : Ideal R}
    (hJ : J ≤ maximalIdeal R) {w : R} (hw : w ∈ maximalIdeal R) :
    ¬ IsUnit (Ideal.Quotient.mk J w) := by
  intro hu
  obtain ⟨v', hv'⟩ := hu.exists_right_inv
  obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective v'
  rw [← map_mul, ← map_one (Ideal.Quotient.mk J), Ideal.Quotient.eq] at hv'
  have h2 : w * v - (w * v - 1) ∈ maximalIdeal R := sub_mem (Ideal.mul_mem_right _ _ hw) (hJ hv')
  rw [sub_sub_cancel] at h2
  exact (maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).2 h2)

variable [IsNoetherianRing (Localization.AtPrime (logVertexIdeal x Y e N nY nE))]

theorem logDropInvRes_mk_mem {z : logVertexAlgebra x Y e N nY nE}
    (hz : z ∈ logVertexIdeal x Y e N nY nE) :
    logDropMk x Y e N nY nE z ∈ maximalIdeal (logDropRing x Y e N nY nE) := by
  have h1 : algebraMap _ (Localization.AtPrime (logVertexIdeal x Y e N nY nE)) z ∈
      maximalIdeal (Localization.AtPrime (logVertexIdeal x Y e N nY nE)) :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff _ (logVertexIdeal x Y e N nY nE) z).2 hz
  rw [logDropMk, AdicCompletion.maximalIdeal_eq_map]
  exact Ideal.mem_map_of_mem _ h1

theorem logDropInvRes_family_mem (k : Fin (s + 1)) :
    logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE) k ∈
      maximalIdeal (logDropRing x Y e N nY nE) := by
  refine Fin.cases ?_ (fun j => ?_) k
  · rw [logDropFamily, Fin.cons_zero]
    exact logDropInvRes_mk_mem x Y e N nY nE
      (Ideal.mem_sup_right (Ideal.subset_span (Or.inl (Or.inl (Or.inl rfl)))))
  · rw [logDropFamily, Fin.cons_succ]
    exact logDropInvRes_mk_mem x Y e N nY nE
      (Ideal.mem_sup_right (Ideal.subset_span (Or.inr ⟨j, rfl⟩)))

theorem logDropInvRes_rad_le_max :
    (Ideal.span (Set.range (logDropFamily x Y e N nY nE
      (logVertexIdeal x Y e N nY nE)))).radical ≤ maximalIdeal (logDropRing x Y e N nY nE) := by
  refine (Ideal.radical_mono (Ideal.span_le.2 ?_)).trans
    (maximalIdeal.isMaximal (logDropRing x Y e N nY nE)).isPrime.radical.le
  rintro _ ⟨k, rfl⟩
  exact logDropInvRes_family_mem x Y e N nY nE k

theorem logDropInvRes_map_mem_iff (d : D) :
    logDropInvResMap x Y e N nY nE d ∈ maximalIdeal (logDropRing x Y e N nY nE) ↔
      d ∈ maximalIdeal D := by
  constructor
  · intro h
    by_contra hd
    exact (notMem_maximalIdeal.2 ((notMem_maximalIdeal.1 hd).map
      (logDropInvResMap x Y e N nY nE))) h
  · intro h
    rw [logDropInvResMap_apply]
    exact logDropInvRes_mk_mem x Y e N nY nE (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ h))

theorem logDropInvRes_exists_sub_mem (hx : ∀ i, x i ∈ maximalIdeal D)
    (hY : ∀ j, Y j ∈ maximalIdeal D) (he : ∀ j, e j ∈ maximalIdeal D)
    (z : logDropRing x Y e N nY nE) :
    ∃ d : D, z - logDropInvResMap x Y e N nY nE d ∈ maximalIdeal (logDropRing x Y e N nY nE) := by
  have := logVertexIdeal_isMaximal x Y e N nY nE hx hY he
  obtain ⟨b, hb⟩ := dropApprox_exists_sub_mem (logVertexIdeal x Y e N nY nE) z 1
  obtain ⟨c, hc⟩ := logDropInvRes_exists_const x Y e N nY nE b
  refine ⟨c, ?_⟩
  rw [pow_one] at hb
  have h2 := logDropInvRes_mk_mem x Y e N nY nE hc
  have h3 : z - logDropInvResMap x Y e N nY nE c =
      (z - logDropMk x Y e N nY nE b) +
        logDropMk x Y e N nY nE (b - algebraMap D (logVertexAlgebra x Y e N nY nE) c) := by
    simp only [logDropInvResMap_apply, logDropMk, RingHom.map_sub]
    ring
  rw [h3]
  exact add_mem hb h2

def logDropInvResQuot : logStratum D e →+* logStratum (logDropRing x Y e N nY nE)
    (logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE)) :=
  Ideal.quotientMap _ (logDropInvResMap x Y e N nY nE) (logDropInvRes_rad_le x Y e N nY nE)

theorem logDropInvResQuot_mk (d : D) :
    logDropInvResQuot x Y e N nY nE (logStratumMk D e d) =
      logStratumMk (logDropRing x Y e N nY nE)
        (logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE))
          (logDropMk x Y e N nY nE (algebraMap D _ d)) :=
  Ideal.quotientMap_mk

theorem logDropInvResQuot_isLocalHom : IsLocalHom (logDropInvResQuot x Y e N nY nE) := by
  refine ⟨fun q hq => ?_⟩
  obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [show Ideal.Quotient.mk _ d = logStratumMk D e d from rfl, logDropInvResQuot_mk,
    ← logDropInvResMap_apply] at hq
  have hd : d ∉ maximalIdeal D := fun hd =>
    logDropInvRes_not_isUnit (logDropInvRes_rad_le_max x Y e N nY nE)
      ((logDropInvRes_map_mem_iff x Y e N nY nE d).2 hd) hq
  exact (notMem_maximalIdeal.1 hd).map _

theorem logDropInvRes_residue (hx : ∀ i, x i ∈ maximalIdeal D)
    (hY : ∀ j, Y j ∈ maximalIdeal D) (he : ∀ j, e j ∈ maximalIdeal D)
    [Nontrivial (logStratum D e)]
    [Nontrivial (logStratum (logDropRing x Y e N nY nE)
      (logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE)))] :
    ∃ π : logStratum D e →+* logStratum (logDropRing x Y e N nY nE)
        (logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE)),
      (∀ d' : D, π (logStratumMk D e d') = logStratumMk (logDropRing x Y e N nY nE)
        (logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE))
          (logDropMk x Y e N nY nE (algebraMap D _ d'))) ∧
      ∃ ε : ResidueField (logStratum D e) ≃+* ResidueField (logStratum (logDropRing x Y e N nY nE)
          (logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE))),
        ∀ z, ε (residue (logStratum D e) z) = residue _ (π z) := by
  have := logDropInvResQuot_isLocalHom x Y e N nY nE
  have hbij : Function.Bijective (ResidueField.map (logDropInvResQuot x Y e N nY nE)) := by
    refine ⟨RingHom.injective _, fun q => ?_⟩
    obtain ⟨w, rfl⟩ := residue_surjective q
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective w
    obtain ⟨d, hd⟩ := logDropInvRes_exists_sub_mem x Y e N nY nE hx hY he z
    refine ⟨residue _ (logStratumMk D e d), ?_⟩
    rw [ResidueField.map_residue, logDropInvResQuot_mk, ← sub_eq_zero, ← RingHom.map_sub,
      residue_eq_zero_iff]
    have hm : logDropMk x Y e N nY nE (algebraMap D _ d) - z ∈
        maximalIdeal (logDropRing x Y e N nY nE) := by
      rw [← neg_sub, ← logDropInvResMap_apply]
      exact neg_mem hd
    have hq := (mem_maximalIdeal _).2 (mem_nonunits_iff.2
      (logDropInvRes_not_isUnit (logDropInvRes_rad_le_max x Y e N nY nE) hm))
    rwa [RingHom.map_sub] at hq
  exact ⟨logDropInvResQuot x Y e N nY nE, logDropInvResQuot_mk x Y e N nY nE,
    RingEquiv.ofBijective _ hbij, fun z => by
      rw [RingEquiv.ofBijective_apply, ResidueField.map_residue]⟩

end DropInvResidue

end LargeCharacteristic.Mixed

end
