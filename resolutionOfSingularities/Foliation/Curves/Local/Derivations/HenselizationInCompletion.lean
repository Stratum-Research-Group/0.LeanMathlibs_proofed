import Foliation.Curves.Local.Derivations.RelativeAlgebraicClosure

open Polynomial
universe u
namespace Foliation.Curves.Local.Derivations
section
variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]

noncomputable def closureSubfield (K : IntermediateField k Ω) : Subfield Ω := K.toSubfield.topologicalClosure

theorem coe_closureSubfield (K : IntermediateField k Ω) : (closureSubfield K : Set Ω) = closure (K : Set Ω) := rfl

theorem mem_closureSubfield_of_mem {K : IntermediateField k Ω} {x : Ω} (hx : x ∈ K) : x ∈ closureSubfield K :=
  subset_closure hx

theorem completeSpace_closureSubfield [CompleteSpace Ω] (K : IntermediateField k Ω) : CompleteSpace (closureSubfield K) :=
  (isClosed_closure : IsClosed (closure (K : Set Ω))).completeSpace_coe

instance instIsUltrametricDistClosureSubfield (K : IntermediateField k Ω) [IsUltrametricDist Ω] : IsUltrametricDist (closureSubfield K) :=
  ⟨fun x y z => IsUltrametricDist.dist_triangle_max (x : Ω) y z⟩

@[reducible] noncomputable def closureSubfieldNontriviallyNormedField (K : IntermediateField k Ω) (h : ∃ a ∈ K, a ≠ 0 ∧ ‖a‖ ≠ 1) :
    NontriviallyNormedField (closureSubfield K) :=
  { (inferInstance : NormedField (closureSubfield K)) with
    non_trivial := by
      obtain ⟨a, haK, ha0, ha1⟩ := h
      rcases lt_or_gt_of_ne ha1 with hlt | hgt
      · refine ⟨⟨a⁻¹, mem_closureSubfield_of_mem (inv_mem haK)⟩, ?_⟩
        change 1 < ‖a⁻¹‖
        rw [norm_inv]
        exact one_lt_inv_iff₀.mpr ⟨norm_pos_iff.mpr ha0, hlt⟩
      · exact ⟨⟨a, mem_closureSubfield_of_mem haK⟩, hgt⟩ }

noncomputable def toClosureSubfield (K : IntermediateField k Ω) : K →+* closureSubfield K where
  toFun x := ⟨x.1, mem_closureSubfield_of_mem x.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem isIntegral_closureSubfield {K : IntermediateField k Ω} {x : Ω} (hx : x ∈ algClosureInCompletion K) :
    IsIntegral (closureSubfield K) x := by
  rw [algClosureInCompletion, mem_relAlgClosure_iff] at hx
  have := IsIntegral.map_of_comp_eq (toClosureSubfield K) (RingHom.id Ω) (by ext x; rfl) hx
  simpa using this

noncomputable abbrev closureAlgClosure (K : IntermediateField k Ω) : IntermediateField (closureSubfield K) Ω := algebraicClosure (closureSubfield K) Ω

theorem mem_closureAlgClosure {K : IntermediateField k Ω} {x : Ω} (hx : x ∈ algClosureInCompletion K) : x ∈ closureAlgClosure K :=
  mem_algebraicClosure_iff'.mpr (isIntegral_closureSubfield hx)

theorem eval₂_coe_closureAlgClosure (K : IntermediateField k Ω) (p : K[X]) (z : closureAlgClosure K) :
    eval₂ (algebraMap K Ω) (z : Ω) p =
      ((eval₂ ((algebraMap (closureSubfield K) (closureAlgClosure K)).comp (toClosureSubfield K)) z p : closureAlgClosure K) : Ω) := by
  have := Polynomial.hom_eval₂ p ((algebraMap (closureSubfield K) (closureAlgClosure K)).comp (toClosureSubfield K)) (algebraMap (closureAlgClosure K) Ω) z
  have hcomp : (algebraMap (closureAlgClosure K) Ω).comp ((algebraMap (closureSubfield K) (closureAlgClosure K)).comp (toClosureSubfield K)) =
      algebraMap K Ω := by ext; rfl
  rw [hcomp] at this
  exact this.symm

theorem closureAut_apply_mem_Ka (K : IntermediateField k Ω) (ρ : closureAlgClosure K ≃ₐ[closureSubfield K] closureAlgClosure K) (x : closureAlgClosure K)
    (hx : (x : Ω) ∈ algClosureInCompletion K) : ((ρ x : closureAlgClosure K) : Ω) ∈ algClosureInCompletion K := by
  rw [algClosureInCompletion, mem_relAlgClosure_iff] at hx ⊢
  obtain ⟨p, hpm, hp⟩ := hx
  refine ⟨p, hpm, ?_⟩
  have hx0 : eval₂ ((algebraMap (closureSubfield K) (closureAlgClosure K)).comp (toClosureSubfield K)) x p = 0 := by
    apply Subtype.ext
    rw [← eval₂_coe_closureAlgClosure]; exact hp
  rw [eval₂_coe_closureAlgClosure]
  have h2 := Polynomial.hom_eval₂ p ((algebraMap (closureSubfield K) (closureAlgClosure K)).comp (toClosureSubfield K)) ρ.toRingHom x
  have h3 : (ρ.toRingHom).comp ((algebraMap (closureSubfield K) (closureAlgClosure K)).comp (toClosureSubfield K)) =
      (algebraMap (closureSubfield K) (closureAlgClosure K)).comp (toClosureSubfield K) := by
    ext c; simp
  rw [h3, hx0, _root_.map_zero] at h2
  simp only [RingEquiv.toRingHom_eq_coe, AlgEquiv.toRingEquiv_toRingHom, RingHom.coe_coe] at h2
  rw [← h2]; rfl

noncomputable def restrictClosureAut (K : IntermediateField k Ω) (ρ : closureAlgClosure K ≃ₐ[closureSubfield K] closureAlgClosure K) : algClosureInCompletion K ≃ₐ[k] algClosureInCompletion K where
  toFun x := ⟨(ρ ⟨x.1, mem_closureAlgClosure x.2⟩ : Ω), closureAut_apply_mem_Ka K ρ _ x.2⟩
  invFun x := ⟨(ρ.symm ⟨x.1, mem_closureAlgClosure x.2⟩ : Ω), closureAut_apply_mem_Ka K ρ.symm _ x.2⟩
  left_inv x := by
    apply Subtype.ext
    show ((ρ.symm (ρ ⟨x.1, mem_closureAlgClosure x.2⟩) : closureAlgClosure K) : Ω) = x.1
    rw [AlgEquiv.symm_apply_apply]
  right_inv x := by
    apply Subtype.ext
    show ((ρ (ρ.symm ⟨x.1, mem_closureAlgClosure x.2⟩) : closureAlgClosure K) : Ω) = x.1
    rw [AlgEquiv.apply_symm_apply]
  map_mul' x y := by
    apply Subtype.ext
    show ((ρ (⟨x.1, mem_closureAlgClosure x.2⟩ * ⟨y.1, mem_closureAlgClosure y.2⟩) : closureAlgClosure K) : Ω) = _
    rw [_root_.map_mul]; rfl
  map_add' x y := by
    apply Subtype.ext
    show ((ρ (⟨x.1, mem_closureAlgClosure x.2⟩ + ⟨y.1, mem_closureAlgClosure y.2⟩) : closureAlgClosure K) : Ω) = _
    rw [_root_.map_add]; rfl
  commutes' c := by
    apply Subtype.ext
    have hz : (⟨((algebraMap k (algClosureInCompletion K) c : algClosureInCompletion K) : Ω), mem_closureAlgClosure (algebraMap k (algClosureInCompletion K) c).2⟩ : closureAlgClosure K) =
        algebraMap (closureSubfield K) (closureAlgClosure K) ⟨algebraMap k Ω c, mem_closureSubfield_of_mem (K.algebraMap_mem c)⟩ := rfl
    show ((ρ ⟨((algebraMap k (algClosureInCompletion K) c : algClosureInCompletion K) : Ω), mem_closureAlgClosure (algebraMap k (algClosureInCompletion K) c).2⟩ : closureAlgClosure K) : Ω) = _
    rw [hz, ρ.commutes]; rfl

theorem restrictClosureAut_apply (K : IntermediateField k Ω) (ρ : closureAlgClosure K ≃ₐ[closureSubfield K] closureAlgClosure K) (x : algClosureInCompletion K) :
    ((restrictClosureAut K ρ x : algClosureInCompletion K) : Ω) = ((ρ ⟨x.1, mem_closureAlgClosure x.2⟩ : closureAlgClosure K) : Ω) := rfl

theorem restrictClosureAut_apply_of_mem (K : IntermediateField k Ω) (ρ : closureAlgClosure K ≃ₐ[closureSubfield K] closureAlgClosure K) (x : algClosureInCompletion K) (hx : (x : Ω) ∈ K) :
    restrictClosureAut K ρ x = x := by
  apply Subtype.ext
  rw [restrictClosureAut_apply]
  have hz : (⟨x.1, mem_closureAlgClosure x.2⟩ : closureAlgClosure K) = algebraMap (closureSubfield K) (closureAlgClosure K) ⟨x.1, mem_closureSubfield_of_mem hx⟩ := rfl
  rw [hz, ρ.commutes]; rfl

theorem norm_closureAut_apply (K : IntermediateField k Ω) [IsUltrametricDist Ω] [CompleteSpace Ω]
    (hnt : ∃ a ∈ K, a ≠ 0 ∧ ‖a‖ ≠ 1) (ρ : closureAlgClosure K ≃ₐ[closureSubfield K] closureAlgClosure K) (z : closureAlgClosure K) :
    ‖((ρ z : closureAlgClosure K) : Ω)‖ = ‖(z : Ω)‖ := by
  letI := closureSubfieldNontriviallyNormedField K hnt
  haveI := completeSpace_closureSubfield K
  haveI : IsUltrametricDist (closureSubfield K) := ⟨fun x y z => IsUltrametricDist.dist_triangle_max (x : Ω) y z⟩
  letI : NormedAlgebra (closureSubfield K) (closureAlgClosure K) :=
    { (inferInstance : Algebra (closureSubfield K) (closureAlgClosure K)) with
      norm_smul_le := fun c x => by
        show ‖((c • x : closureAlgClosure K) : Ω)‖ ≤ ‖(c : Ω)‖ * ‖(x : Ω)‖
        rw [IntermediateField.coe_smul, Algebra.smul_def]
        exact norm_mul_le _ _ }
  have h1 := NormedAlgebra.norm_eq_spectralNorm (closureSubfield K) (ρ z)
  have h2 := NormedAlgebra.norm_eq_spectralNorm (closureSubfield K) z
  have h3 := spectralNorm_eq_of_equiv ρ z
  change ‖ρ z‖ = ‖z‖
  rw [h1, h2, ← h3]

theorem exists_closureAut_apply_ne (K : IntermediateField k Ω) [CharZero k] [IsAlgClosed Ω] {a : Ω}
    (ha : a ∈ algClosureInCompletion K) (hna : a ∉ closureSubfield K) :
    ∃ ρ : closureAlgClosure K ≃ₐ[closureSubfield K] closureAlgClosure K, ((ρ ⟨a, mem_closureAlgClosure ha⟩ : closureAlgClosure K) : Ω) ≠ a := by
  have hi := isIntegral_closureSubfield ha
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  haveI : CharZero (closureSubfield K) := ⟨fun m n h => Nat.cast_injective (R := Ω) (by simpa using congrArg Subtype.val h)⟩
  set p := minpoly (closureSubfield K) a with hp
  have hirr : Irreducible p := minpoly.irreducible hi
  have hsep : p.Separable := hirr.separable
  have hcard := card_rootSet_eq_natDegree (K := Ω) hsep (IsAlgClosed.splits _)
  have hdeg1 : p.natDegree ≠ 1 := by
    intro h1
    rw [hp, minpoly.natDegree_eq_one_iff] at h1
    obtain ⟨c, hc⟩ := h1
    exact hna (hc ▸ c.2)
  have hdeg : 1 < p.natDegree := by
    have := minpoly.natDegree_pos hi
    rw [← hp] at this
    omega
  have hmem : a ∈ p.rootSet Ω := (mem_rootSet.mpr ⟨minpoly.ne_zero hi, minpoly.aeval _ _⟩)
  obtain ⟨b, hb⟩ := Fintype.exists_ne_of_one_lt_card (hcard ▸ hdeg) ⟨a, hmem⟩
  have hb' : (b : Ω) ≠ a := fun h => hb (Subtype.ext h)
  have hbroot : aeval (b : Ω) p = 0 := (mem_rootSet.mp b.2).2
  have hbmin : p = minpoly (closureSubfield K) (b : Ω) :=
    minpoly.eq_of_irreducible_of_monic hirr hbroot (minpoly.monic hi)
  have hbE : (b : Ω) ∈ closureAlgClosure K := mem_algebraicClosure_iff'.mpr ⟨p, minpoly.monic hi, hbroot⟩
  have hinj : Function.Injective (algebraMap (closureAlgClosure K) Ω) := (algebraMap (closureAlgClosure K) Ω).injective
  have heq : minpoly (closureSubfield K) (⟨b, hbE⟩ : closureAlgClosure K) = minpoly (closureSubfield K) (⟨a, mem_closureAlgClosure ha⟩ : closureAlgClosure K) := by
    rw [← minpoly.algebraMap_eq hinj, ← minpoly.algebraMap_eq hinj]
    exact hbmin.symm
  obtain ⟨ρ, hρ⟩ := MulAction.mem_orbit_iff.mp ((Normal.minpoly_eq_iff_mem_orbit (closureAlgClosure K)).mp heq)
  refine ⟨ρ, ?_⟩
  rw [AlgEquiv.smul_def] at hρ
  rw [hρ]
  exact hb'

end

variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]

open Derivations in

theorem Kh_subset_completionIn (K : IntermediateField k Ω) (h : IsStandardSetup K) : henselizationField K ⊆ completionIn K := by
  obtain ⟨hch, hU, hS⟩ := h
  haveI := hch; haveI := hU; haveI := hS.isAlgClosed; haveI := hS.completeSpace
  rintro a ⟨haKa, hfix⟩
  by_contra hna
  have hna' : a ∉ closureSubfield K := fun h => hna (by
    show a ∈ closure (K : Set Ω)
    rw [← coe_closureSubfield]; exact h)
  obtain ⟨ρ, hρ⟩ := exists_closureAut_apply_ne K haKa hna'
  have hτ : restrictClosureAut K ρ ∈ decompositionGroup K :=
    ⟨fun x hx => restrictClosureAut_apply_of_mem K ρ x hx, fun x => by rw [restrictClosureAut_apply]; exact norm_closureAut_apply K hS.exists_norm_ne_one ρ _⟩
  have := congrArg Subtype.val (hfix _ hτ)
  rw [restrictClosureAut_apply] at this
  exact hρ this

end Foliation.Curves.Local.Derivations
