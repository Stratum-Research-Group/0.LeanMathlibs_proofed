import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.AbhyankarInequality.LocalMonomializationProperties
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.ImmediateExtensions.HenselizationSeparableDescent
open Desingularization.SemistableReduction.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]

theorem isSeparable_mono {S S' : IntermediateField k Ω} (h : S ≤ S') {a : Ω} (ha : IsSeparable S a) :
    IsSeparable S' a := by
  let _ : Algebra S S' := (IntermediateField.inclusion h).toRingHom.toAlgebra
  have _ : IsScalarTower S S' Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact ha.tower_top S'

theorem isIntegral_mono {S S' : IntermediateField k Ω} (h : S ≤ S') {a : Ω} (ha : IsIntegral S a) :
    IsIntegral S' a := by
  let _ : Algebra S S' := (IntermediateField.inclusion h).toRingHom.toAlgebra
  have _ : IsScalarTower S S' Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact ha.tower_top

theorem isSeparable_of_mem {S : IntermediateField k Ω} {a : Ω} (ha : a ∈ S) : IsSeparable S a :=
  isSeparable_algebraMap (⟨a, ha⟩ : S)

theorem exists_map_eq_of_coeff_mem (S : IntermediateField k Ω) (R : Polynomial Ω) (hR : ∀ i, R.coeff i ∈ S) :
    ∃ Q : Polynomial S, Q.map (algebraMap S Ω) = R :=
  (mem_lifts R).1 ((lifts_iff_coeff_lifts R).2 fun n => ⟨⟨_, hR n⟩, rfl⟩)

theorem eq_zero_of_natDegree_lt_minpoly (S : IntermediateField k Ω) {γ : Ω} (R : Polynomial Ω) (hR : ∀ i, R.coeff i ∈ S)
    (h0 : R.eval γ = 0) (hd : R.natDegree < (minpoly S γ).natDegree) : R = 0 := by
  obtain ⟨Q, rfl⟩ := exists_map_eq_of_coeff_mem S R hR
  by_contra hne
  have hQ : Q ≠ 0 := by rintro rfl; simp at hne
  have ha : aeval γ Q = 0 := by rw [aeval_def, eval₂_eq_eval_map]; exact h0
  have := natDegree_le_natDegree (minpoly.degree_le_of_ne_zero S γ hQ ha)
  rw [natDegree_map_eq_of_injective (algebraMap S Ω).injective] at hd
  omega

theorem natDegree_minpoly_le (S : IntermediateField k Ω) {γ : Ω} (P : Polynomial Ω) (hP : P.Monic)
    (hS : ∀ i, P.coeff i ∈ S) (h0 : P.eval γ = 0) : (minpoly S γ).natDegree ≤ P.natDegree := by
  obtain ⟨Q, rfl⟩ := exists_map_eq_of_coeff_mem S P hS
  have hQ : Q.Monic := monic_of_injective (algebraMap S Ω).injective hP
  have ha : aeval γ Q = 0 := by rw [aeval_def, eval₂_eq_eval_map]; exact h0
  rw [natDegree_map_eq_of_injective (algebraMap S Ω).injective]
  exact natDegree_le_natDegree (minpoly.min S γ hQ ha)

theorem coeff_mem_of_roots_mem [IsAlgClosed Ω] (S : IntermediateField k Ω) (P : Polynomial Ω) (hP : P.Monic)
    (hr : ∀ r ∈ P.roots, r ∈ S) (i : ℕ) : P.coeff i ∈ S := by
  have h := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hP IsAlgClosed.card_roots_eq_natDegree
  have hl : P ∈ lifts (algebraMap S Ω) := by
    rw [← h]
    refine Subsemiring.multiset_prod_mem _ _ fun q hq => ?_
    obtain ⟨r, hr', rfl⟩ := Multiset.mem_map.1 hq
    exact (mem_lifts _).2 ⟨X - C ⟨r, hr r hr'⟩, by simp⟩
  obtain ⟨c, hc⟩ := (lifts_iff_coeff_lifts P).1 hl i
  rw [← hc]; exact c.2

end Desingularization.SemistableReduction.ImmediateExtensions.HenselizationSeparableDescent

namespace Desingularization.SemistableReduction.ImmediateExtensions.HenselizationSeparableDescent
open Desingularization.SemistableReduction.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]

theorem mem_of_aeval_minpoly_eq_zero {M Ms : IntermediateField k Ω} (hMs : ∀ a, a ∈ Ms ↔ IsSeparable M a) {γ : Ω}
    (hγ : γ ∈ Ms) {r : Ω} (hr : aeval r (minpoly M γ) = 0) : r ∈ Ms := by
  have hs := (hMs γ).1 hγ
  have hi := hs.isIntegral
  have := minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hi) hr (minpoly.monic hi)
  rw [hMs]; show (minpoly M r).Separable; rw [← this]; exact hs

theorem coeff_map_minpoly_mem_of_separable [IsAlgClosed Ω] {M Ms H : IntermediateField k Ω}
    (hMs : ∀ a, a ∈ Ms ↔ IsSeparable M a) (hMH : M ≤ H) {γ : Ω} (hγ : γ ∈ Ms) (i : ℕ) :
    ((minpoly H γ).map (algebraMap H Ω)).coeff i ∈ Ms := by
  have hi : IsIntegral M γ := ((hMs γ).1 hγ).isIntegral
  have hiH := isIntegral_mono hMH hi
  refine coeff_mem_of_roots_mem Ms _ ((minpoly.monic hiH).map _) (fun r hr => mem_of_aeval_minpoly_eq_zero hMs hγ ?_) i
  obtain ⟨Q, hQ⟩ := exists_map_eq_of_coeff_mem H ((minpoly M γ).map (algebraMap M Ω)) (fun n => by
    rw [coeff_map]; exact hMH (Subtype.prop _))
  have hQ0 : aeval γ Q = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, hQ, ← eval₂_eq_eval_map, ← aeval_def, minpoly.aeval]
  have hd := Polynomial.map_dvd (algebraMap H Ω) (minpoly.dvd H γ hQ0)
  rw [hQ] at hd
  have hr0 : ((minpoly H γ).map (algebraMap H Ω)).eval r = 0 := (mem_roots'.1 hr).2
  have := eval_eq_zero_of_dvd_of_eval_eq_zero hd hr0
  rw [aeval_def, eval₂_eq_eval_map]; exact this

theorem mem_of_mem_adjoin_separable_of_mem [IsAlgClosed Ω] {M Ms H E F : IntermediateField k Ω}
    (hMs : ∀ a, a ∈ Ms ↔ IsSeparable M a) (hMH : M ≤ H) (hE : ∀ a, a ∈ E ↔ a ∈ Ms ∧ a ∈ H)
    (hEF : E ≤ F) (hFH : F ≤ H) (hMF : M ≤ F) {γ : Ω} (hγ : γ ∈ Ms) {a : Ω}
    (ha : a ∈ adjoin F {γ}) (haH : a ∈ H) : a ∈ F := by
  have hi : IsIntegral M γ := ((hMs γ).1 hγ).isIntegral
  have hiF := isIntegral_mono hMF hi
  have hiH := isIntegral_mono hMH hi
  set P := (minpoly H γ).map (algebraMap H Ω) with hPdef
  have hPE : ∀ i, P.coeff i ∈ F := fun i => hEF ((hE _).2 ⟨coeff_map_minpoly_mem_of_separable hMs hMH hγ i, by
    rw [hPdef, coeff_map]; exact Subtype.prop _⟩)
  have hdF : (minpoly F γ).natDegree ≤ (minpoly H γ).natDegree := by
    have := natDegree_minpoly_le F P ((minpoly.monic hiH).map _) hPE (by
      rw [hPdef, ← eval₂_eq_eval_map, ← aeval_def, minpoly.aeval])
    rwa [hPdef, natDegree_map_eq_of_injective (algebraMap H Ω).injective] at this
  have ha' : a ∈ (adjoin F {γ}).toSubalgebra := ha
  rw [adjoin_simple_toSubalgebra_of_isAlgebraic hiF.isAlgebraic,
    Algebra.adjoin_singleton_eq_range_aeval] at ha'
  obtain ⟨g, hg⟩ := ha'
  set g' := g %ₘ minpoly F γ with hg'def
  have hg' : aeval γ g' = a := by
    rw [hg'def, aeval_modByMonic_eq_self_of_root (minpoly.aeval F γ)]; exact hg
  have hdg : g'.natDegree < (minpoly F γ).natDegree :=
    natDegree_modByMonic_lt g (minpoly.monic hiF) (minpoly.ne_one F γ)
  set R := g'.map (algebraMap F Ω) - C a with hRdef
  have hR : ∀ i, R.coeff i ∈ H := by
    intro i
    rw [hRdef, coeff_sub, coeff_map, coeff_C]
    refine sub_mem (hFH (Subtype.prop _)) ?_
    split_ifs
    · exact haH
    · exact zero_mem _
  have hR0 : R.eval γ = 0 := by
    rw [hRdef, eval_sub, eval_C, ← eval₂_eq_eval_map, ← aeval_def, hg', sub_self]
  have hRd : R.natDegree < (minpoly H γ).natDegree := by
    have h1 : R.natDegree ≤ g'.natDegree := by
      refine (natDegree_sub_le _ _).trans ?_
      rw [natDegree_C, natDegree_map_eq_of_injective (algebraMap F Ω).injective]; simp
    omega
  have hR' := eq_zero_of_natDegree_lt_minpoly H R hR hR0 hRd
  have h0 := congrArg (fun q => q.coeff 0) hR'
  simp only [hRdef, coeff_sub, coeff_map, coeff_C_zero, coeff_zero, sub_eq_zero] at h0
  rw [← h0]; exact Subtype.prop _

theorem exists_adjoin_finset_le_adjoin_simple {E F Ms : IntermediateField k Ω} (hEF : E ≤ F) (hEMs : E ≤ Ms) (γs : Finset Ω)
    (hγs : (γs : Set Ω) ⊆ Ms) (hsep : ∀ x ∈ γs, IsSeparable E x) :
    ∃ γ ∈ Ms, adjoin F (γs : Set Ω) ≤ adjoin F {γ} := by
  have : FiniteDimensional E (adjoin E (γs : Set Ω)) :=
    finiteDimensional_adjoin fun x hx => (hsep x hx).isIntegral
  have : Algebra.IsSeparable E (adjoin E (γs : Set Ω)) :=
    (isSeparable_adjoin_iff_isSeparable E Ω).2 fun x hx => hsep x hx
  obtain ⟨α, hα⟩ := Field.exists_primitive_element E (adjoin E (γs : Set Ω))
  have h1 : adjoin E {(α : Ω)} = adjoin E (γs : Set Ω) := by
    simpa only [lift_adjoin_simple, lift_top] using congrArg lift hα
  have hsub : ∀ x ∈ adjoin E (γs : Set Ω), x ∈ Ms := by
    intro x hx
    have hx' : x ∈ (adjoin E (γs : Set Ω)).restrictScalars k := hx
    rw [restrictScalars_adjoin] at hx'
    exact (adjoin_le_iff.2 (Set.union_subset hEMs hγs)) hx'
  refine ⟨α, hsub _ α.2, adjoin_le_iff.2 fun x hx => ?_⟩
  have hx1 : x ∈ adjoin E {(α : Ω)} := by rw [h1]; exact subset_adjoin E _ hx
  have hx2 : x ∈ (adjoin E {(α : Ω)}).restrictScalars k := hx1
  rw [restrictScalars_adjoin] at hx2
  have hle : adjoin k ((E : Set Ω) ∪ {(α : Ω)}) ≤ (adjoin F {(α : Ω)}).restrictScalars k := by
    refine adjoin_le_iff.2 (Set.union_subset (fun y hy => ?_) ?_)
    · exact (adjoin F {(α : Ω)}).algebraMap_mem ⟨y, hEF hy⟩
    · exact Set.singleton_subset_iff.2 (subset_adjoin F _ rfl)
  exact hle hx2

end Desingularization.SemistableReduction.ImmediateExtensions.HenselizationSeparableDescent

namespace Desingularization.SemistableReduction.ImmediateExtensions.HenselizationSeparableDescent
open Desingularization.SemistableReduction.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem henselization_mono (hB : HenselizationIsImmediateIdempotent k Ω w) {F L : IntermediateField k Ω} (h : F ≤ L) :
    Desingularization.henselization w F ⊆ Desingularization.henselization w L :=
  (hB L).2.2.1 F fun _ hx => (hB L).2.1 (h hx)

theorem exists_finset_mem_adjoin (A : Set Ω) (s : Finset Ω) (hs : ∀ x ∈ s, x ∈ adjoin k A) :
    ∃ t : Finset Ω, (t : Set Ω) ⊆ A ∧ ∀ x ∈ s, x ∈ adjoin k (t : Set Ω) := by
  classical
  revert hs
  refine Finset.induction_on s (fun _ => ⟨∅, by simp, by simp⟩) ?_
  intro a s _ ih hs
  obtain ⟨t, ht, hts⟩ := ih fun x hx => hs x (Finset.mem_insert_of_mem hx)
  obtain ⟨t', ht', hat⟩ := exists_finset_of_mem_adjoin (hs a (Finset.mem_insert_self a s))
  refine ⟨t ∪ t', by rw [Finset.coe_union]; exact Set.union_subset ht ht', fun x hx => ?_⟩
  have hmono : ∀ v : Finset Ω, v ⊆ t ∪ t' →
      adjoin k (v : Set Ω) ≤ adjoin k ((t ∪ t' : Finset Ω) : Set Ω) :=
    fun v hv => adjoin.mono _ _ _ (by exact_mod_cast hv)
  rcases Finset.mem_insert.1 hx with rfl | hx
  · exact hmono t' Finset.subset_union_right hat
  · exact hmono t Finset.subset_union_left (hts x hx)

theorem exists_finset_mem_henselization_adjoin (hB : HenselizationIsImmediateIdempotent k Ω w) (hHF : MemHenselizationOfFinitelyGenerated k Ω w) (F : IntermediateField k Ω)
    (s : Finset Ω) (hs : ∀ x ∈ s, x ∈ Desingularization.henselization w F) :
    ∃ t : Finset Ω, (t : Set Ω) ⊆ F ∧ ∀ x ∈ s, x ∈ Desingularization.henselization w (adjoin k (t : Set Ω)) := by
  classical
  revert hs
  refine Finset.induction_on s (fun _ => ⟨∅, by simp, by simp⟩) ?_
  intro a s _ ih hs
  obtain ⟨t, ht, hts⟩ := ih fun x hx => hs x (Finset.mem_insert_of_mem hx)
  obtain ⟨t', ht', hat⟩ := hHF F a (hs a (Finset.mem_insert_self a s))
  refine ⟨t ∪ t', by rw [Finset.coe_union]; exact Set.union_subset ht ht', fun x hx => ?_⟩
  have hmono : ∀ v : Finset Ω, v ⊆ t ∪ t' →
      Desingularization.henselization w (adjoin k (v : Set Ω)) ⊆ Desingularization.henselization w (adjoin k ((t ∪ t' : Finset Ω) : Set Ω)) :=
    fun v hv => henselization_mono hB (adjoin.mono _ _ _ (by exact_mod_cast hv))
  rcases Finset.mem_insert.1 hx with rfl | hx
  · exact hmono t' Finset.subset_union_right hat
  · exact hmono t Finset.subset_union_left (hts x hx)

theorem essFiniteType_sup_adjoin {M : IntermediateField k Ω} (hM : Algebra.EssFiniteType k M) (S : Finset Ω) :
    Algebra.EssFiniteType k (M ⊔ adjoin k (S : Set Ω) : IntermediateField k Ω) := by
  classical
  obtain ⟨sM, hsM⟩ := IntermediateField.essFiniteType_iff.1 hM
  exact IntermediateField.essFiniteType_iff.2 ⟨sM ∪ S, by rw [Finset.coe_union, adjoin_union, hsM]⟩

end Desingularization.SemistableReduction.ImmediateExtensions.HenselizationSeparableDescent

namespace Desingularization.SemistableReduction.ImmediateExtensions.HenselizationSeparableDescent
open Desingularization.SemistableReduction.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem henselizationSeparableDescent [IsAlgClosed Ω] (hB : HenselizationIsImmediateIdempotent k Ω w) (hI : HenselizationIsConjugateIsometric k Ω w) (hU : ConjugateIsometricHenselianAndGoesUp k Ω w)
    (hHF : MemHenselizationOfFinitelyGenerated k Ω w) : LocalMonomialization.HenselizationSeparableDescent k Ω w := by
  intro K M Ms T hK hM hMs hMK hT hKs
  classical
  obtain ⟨H, hH⟩ := (hB K).1
  have memH : ∀ x, x ∈ Desingularization.henselization w K → x ∈ H := fun x hx => by rw [← SetLike.mem_coe, hH]; exact hx
  have hMH : M ≤ H := fun x hx => memH x (hMK hx)
  have hTH : T ∈ H := memH T hT
  have hMMs : M ≤ Ms := fun x hx => (hMs x).2 (isSeparable_of_mem hx)
  have hE : ∀ a, a ∈ Ms ⊓ H ↔ a ∈ Ms ∧ a ∈ H := fun a => IntermediateField.mem_inf
  have hME : M ≤ Ms ⊓ H := le_inf hMMs hMH
  obtain ⟨F, hF⟩ := (hB (Ms ⊓ H ⊔ k⟮T⟯)).1
  have memF : ∀ x, x ∈ Desingularization.henselization w (Ms ⊓ H ⊔ k⟮T⟯) → x ∈ F := fun x hx => by
    rw [← SetLike.mem_coe, hF]; exact hx
  have hEF : Ms ⊓ H ≤ F := fun x hx => memF x ((hB _).2.1 ((le_sup_left : Ms ⊓ H ≤ _) hx))
  have hGenMemField : T ∈ F := memF T ((hB _).2.1 ((le_sup_right : k⟮T⟯ ≤ Ms ⊓ H ⊔ k⟮T⟯)
    (mem_adjoin_simple_self k T)))
  have hETH : Ms ⊓ H ⊔ k⟮T⟯ ≤ H := sup_le inf_le_right (adjoin_simple_le_iff.2 hTH)
  have hFH : F ≤ H := fun x hx => by
    have h1 : x ∈ Desingularization.henselization w (Ms ⊓ H ⊔ k⟮T⟯) := by rw [← hF]; exact hx
    exact memH x ((hB K).2.2.1 _ (fun y hy => by rw [← hH]; exact hETH hy) h1)
  have hMF : M ≤ F := hME.trans hEF
  have hConjIsometric : IsConjugateIsometric w F := hI _ F hF
  have hFL : F ≤ (adjoin F (Ms : Set Ω)).restrictScalars k :=
    fun x hx => (adjoin F (Ms : Set Ω)).algebraMap_mem ⟨x, hx⟩
  have hMsL : Ms ≤ (adjoin F (Ms : Set Ω)).restrictScalars k := fun x hx => subset_adjoin F _ hx
  have hintL : ∀ a ∈ (adjoin F (Ms : Set Ω)).restrictScalars k, IsIntegral F a := by
    have : Algebra.IsAlgebraic F (adjoin F (Ms : Set Ω)) :=
      isAlgebraic_adjoin fun x hx => isIntegral_mono hMF ((hMs x).1 hx).isIntegral
    intro a ha
    exact (IntermediateField.isIntegral_iff (x := (⟨a, ha⟩ : adjoin F (Ms : Set Ω)))).1
      (Algebra.IsIntegral.isIntegral _)
  have hGL := (hU F hConjIsometric).2 _ hFL hintL
  have hLL := (hU _ hGL).1
  have hKL : ∀ a ∈ K, a ∈ adjoin F (Ms : Set Ω) := by
    intro a ha
    have h2 : Ms ⊔ k⟮T⟯ ≤ (adjoin F (Ms : Set Ω)).restrictScalars k :=
      sup_le hMsL (adjoin_simple_le_iff.2 (hFL hGenMemField))
    have h3 := (hB _).2.2.1 (Ms ⊔ k⟮T⟯) (fun y hy => (hB _).2.1 (h2 hy)) (hKs ha)
    rw [hLL] at h3; exact h3
  have hKF : ∀ a ∈ K, a ∈ F := by
    intro a ha
    obtain ⟨γs, hγs, haγ⟩ := exists_finset_of_mem_adjoin (hKL a ha)
    obtain ⟨γ, hγ, hle⟩ := exists_adjoin_finset_le_adjoin_simple hEF inf_le_left γs hγs
      (fun x hx => isSeparable_mono hME ((hMs x).1 (hγs hx)))
    exact mem_of_mem_adjoin_separable_of_mem hMs hMH hE hEF hFH hMF hγ (hle haγ) (memH a ((hB K).2.1 ha))
  obtain ⟨sK, hsK⟩ := IntermediateField.essFiniteType_iff.1 hK
  obtain ⟨u, hu, hgen⟩ := exists_finset_mem_henselization_adjoin hB hHF (Ms ⊓ H ⊔ k⟮T⟯) sK (fun x hx => by
    rw [← hF]; exact hKF x (by rw [← hsK]; exact subset_adjoin k _ hx))
  have hEadj : Ms ⊓ H ⊔ k⟮T⟯ = adjoin k (((Ms ⊓ H : IntermediateField k Ω) : Set Ω) ∪ {T}) := by
    rw [adjoin_union, adjoin_self]
  obtain ⟨t, ht, hut⟩ := exists_finset_mem_adjoin _ u (fun x hx => by rw [← hEadj]; exact hu hx)
  have hFilterSubInf : ((t.filter (· ∈ Ms ⊓ H) : Finset Ω) : Set Ω) ⊆ Ms ⊓ H :=
    fun x hx => (Finset.mem_filter.1 hx).2
  have hlMs : M ⊔ adjoin k ((t.filter (· ∈ Ms ⊓ H) : Finset Ω) : Set Ω) ≤ Ms :=
    sup_le hMMs (adjoin_le_iff.2 fun x hx => ((hE x).1 (hFilterSubInf hx)).1)
  have hlH : M ⊔ adjoin k ((t.filter (· ∈ Ms ⊓ H) : Finset Ω) : Set Ω) ≤ H :=
    sup_le hMH (adjoin_le_iff.2 fun x hx => ((hE x).1 (hFilterSubInf hx)).2)
  set l := M ⊔ adjoin k ((t.filter (· ∈ Ms ⊓ H) : Finset Ω) : Set Ω) with hldef
  have htl : adjoin k (t : Set Ω) ≤ l ⊔ k⟮T⟯ := by
    refine adjoin_le_iff.2 fun x hx => ?_
    by_cases hxE : x ∈ Ms ⊓ H
    · exact (le_sup_left : l ≤ l ⊔ k⟮T⟯) ((le_sup_right : adjoin k _ ≤ l)
        (subset_adjoin k _ (Finset.mem_filter.2 ⟨hx, hxE⟩)))
    · have hxT : x = T := by
        rcases ht hx with h | h
        · exact absurd h hxE
        · exact Set.mem_singleton_iff.1 h
      rw [hxT]; exact (le_sup_right : k⟮T⟯ ≤ l ⊔ k⟮T⟯) (mem_adjoin_simple_self k T)
  refine ⟨l, le_sup_left, hlMs, essFiniteType_sup_adjoin hM _, Set.Subset.antisymm ?_ ?_⟩
  · exact (hB K).2.2.1 _ (fun y hy => by rw [← hH]; exact (sup_le hlH (adjoin_simple_le_iff.2 hTH)) hy)
  · obtain ⟨Hl, hHl⟩ := (hB (l ⊔ k⟮T⟯)).1
    have hKHl : K ≤ Hl := by
      rw [← hsK]
      refine adjoin_le_iff.2 fun g hg => ?_
      show g ∈ (Hl : Set Ω)
      rw [hHl]
      have h2 : adjoin k (u : Set Ω) ≤ adjoin k (t : Set Ω) := adjoin_le_iff.2 fun x hx => hut x hx
      exact henselization_mono hB (h2.trans htl) (hgen g hg)
    exact (hB (l ⊔ k⟮T⟯)).2.2.1 K (fun y hy => by rw [← hHl]; exact hKHl hy)

end Desingularization.SemistableReduction.ImmediateExtensions.HenselizationSeparableDescent

namespace Desingularization.SemistableReduction.ImmediateExtensions

theorem henselizationSeparableDescent_of_isTrivialOnBase {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {Ω : Type u} [Field Ω] [Algebra k Ω]
    [IsAlgClosed Ω] {w : Valuation Ω ℝ≥0} (_hw : IsTrivialOnBase k Ω w) (hHBasic : HenselizationIsImmediateIdempotent k Ω w)
    (hHIso : HenselizationIsConjugateIsometric k Ω w) (hIsoUp : ConjugateIsometricHenselianAndGoesUp k Ω w) (hHensFin : MemHenselizationOfFinitelyGenerated k Ω w) : LocalMonomialization.HenselizationSeparableDescent k Ω w :=
  HenselizationSeparableDescent.henselizationSeparableDescent hHBasic hHIso hIsoUp hHensFin

end Desingularization.SemistableReduction.ImmediateExtensions
