import Foliation.Curves.LocalToGlobal.CotangentQuotientConnection
import Foliation.Algebra.CyclicVector
import Foliation.Curves.LocalToGlobal.GradedCyclicDecomposition
import Foliation.Curves.LocalToGlobal.NilpotentEndomorphismCriteria
import Foliation.Statement.LocalUniformizationAfterFiniteGaloisExtensionRankOne

namespace Foliation.Curves.LocalToGlobal

open IsLocalRing DirectSum Module

section Reindex

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem exists_fin_reindex_nonempty_fibres {ι' : Type*} [Fintype ι'] (d : ι' → ℕ) (F : (Σ c, Fin (d c)) → V)
    (hli : LinearIndependent K F) (hsp : Submodule.span K (Set.range F) = ⊤) :
    ∃ (s : ℕ) (e : Fin s → ι'), (∀ k, 0 < d (e k)) ∧
      LinearIndependent K (fun p : Σ k : Fin s, Fin (d (e k)) => F ⟨e p.1, p.2⟩) ∧
      Submodule.span K (Set.range fun p : Σ k : Fin s, Fin (d (e k)) => F ⟨e p.1, p.2⟩) = ⊤ := by
  classical
  let eq := Fintype.equivFin {c : ι' // 0 < d c}
  let e : Fin (Fintype.card {c : ι' // 0 < d c}) → ι' := fun k => (eq.symm k).1
  let g : (Σ k : Fin (Fintype.card {c : ι' // 0 < d c}), Fin (d (e k))) → (Σ c, Fin (d c)) :=
    fun p => ⟨e p.1, p.2⟩
  have hg : Function.Injective g := by
    rintro ⟨k, j⟩ ⟨k', j'⟩ h
    simp only [g, Sigma.mk.inj_iff] at h
    obtain ⟨h1, h2⟩ := h
    have : k = k' := eq.symm.injective (Subtype.ext h1)
    subst this
    rw [eq_of_heq h2]
  have hgs : Function.Surjective g := by
    rintro ⟨c, j⟩
    have hc : 0 < d c := Fin.pos j
    have hk : e (eq ⟨c, hc⟩) = c := by simp [e]
    refine ⟨⟨eq ⟨c, hc⟩, Fin.cast (congrArg d hk).symm j⟩, ?_⟩
    exact Sigma.ext hk ((Fin.heq_ext_iff (congrArg d hk)).mpr rfl)
  refine ⟨_, e, fun k => (eq.symm k).2, hli.comp g hg, ?_⟩
  rw [← hsp]
  exact congrArg _ (hgs.range_comp F)

end Reindex

section B1

universe u

variable {k : Type*} [Field k] [CharZero k] {R Ξ : Type u} [CommRing R] [Algebra k R]
  [IsLocalRing R] [AddCommGroup Ξ] [DecidableEq Ξ] (𝒜 : Ξ → AddSubgroup R) [GradedRing 𝒜]

theorem charZero_residueField_of_algebra (k : Type*) [Field k] [CharZero k] [Algebra k R] :
    CharZero (ResidueField R) :=
  charZero_of_injective_ringHom (f := (residue R).comp (algebraMap k R))
    (RingHom.injective _)

theorem residueDerivation_eq_zero_of_homogeneous_ne_zero (hm : ∀ χ ≠ 0, ∀ x ∈ 𝒜 χ, x ∈ maximalIdeal R)
    (δ : Derivation k R R) (hδ : ∀ x ∈ maximalIdeal R, δ x ∈ maximalIdeal R)
    (ξ : Ξ) (hξ : ∀ χ, ∀ x ∈ 𝒜 χ, δ x ∈ 𝒜 (χ + ξ)) (hξ0 : ξ ≠ 0) : residueDerivation δ hδ = 0 := by
  ext c
  obtain ⟨h, rfl⟩ := residue_surjective c
  rw [residue_eq_residue_decompose_zero 𝒜 hm h, residueDerivation_residue, Derivation.zero_apply,
    residue_eq_zero_iff]
  apply hm ξ hξ0
  have := hξ 0 _ (decompose 𝒜 h 0).2
  rwa [zero_add] at this

theorem degree_eq_zero_of_residueDerivation_ne_zero (hm : ∀ χ ≠ 0, ∀ x ∈ 𝒜 χ, x ∈ maximalIdeal R)
    (δ : Derivation k R R) (hδ : ∀ x ∈ maximalIdeal R, δ x ∈ maximalIdeal R)
    (ξ : Ξ) (hξ : ∀ χ, ∀ x ∈ 𝒜 χ, δ x ∈ 𝒜 (χ + ξ)) (hT : residueDerivation δ hδ ≠ 0) : ξ = 0 := by
  by_contra h
  exact hT (residueDerivation_eq_zero_of_homogeneous_ne_zero 𝒜 hm δ hδ ξ hξ h)

def restrictStableAddHom {V : Type*} [AddCommGroup V] {K : Type*} [Field K] [Module K V] (f : V →+ V)
    (W : Submodule K V) (hW : ∀ w ∈ W, f w ∈ W) : W →+ W where
  toFun w := ⟨f w, hW w w.2⟩
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

theorem restrictStableAddHom_iterate {V : Type*} [AddCommGroup V] {K : Type*} [Field K] [Module K V]
    (f : V →+ V) (W : Submodule K V) (hW : ∀ w ∈ W, f w ∈ W) (i : ℕ) (w : W) :
    (((restrictStableAddHom f W hW)^[i] w : W) : V) = (⇑f)^[i] (w : V) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    rfl

theorem iterate_mem_of_mapsTo {V : Type*} (f : V → V) (W : Set V) (hW : ∀ w ∈ W, f w ∈ W) (i : ℕ) :
    ∀ w ∈ W, f^[i] w ∈ W := by
  induction i with
  | zero => intro w hw; exact hw
  | succ i ih => intro w hw; rw [Function.iterate_succ_apply]; exact ih _ (hW w hw)

def IsHomogeneousBlockBasis {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup ι]
    (N : ι → Submodule K V) (ξ : ι) (f : V → V) (s : ℕ) (χ : Fin s → ι) (v : Fin s → V)
    (q : Fin s → ℕ) (α : ∀ k, Fin (q k) → K) : Prop :=
  (∀ k, 0 < q k) ∧ (∀ k, v k ∈ N (χ k)) ∧
  (∀ p : Σ k, Fin (q k), f^[p.2] (v p.1) ∈ N (χ p.1 + (p.2 : ℕ) • ξ)) ∧
  (∀ k, f^[q k] (v k) = -∑ j, α k j • f^[j] (v k)) ∧
  LinearIndependent K (fun p : Σ k, Fin (q k) => f^[p.2] (v p.1)) ∧
  Submodule.span K (Set.range fun p : Σ k, Fin (q k) => f^[p.2] (v p.1)) = ⊤

theorem exists_homogeneousBlockBasis_of_residueDerivation_ne_zero [IsNoetherianRing R] [Fintype Ξ] (hm : ∀ χ ≠ 0, ∀ x ∈ 𝒜 χ, x ∈ maximalIdeal R)
    (δ : Derivation k R R) (hδ : ∀ x ∈ maximalIdeal R, δ x ∈ maximalIdeal R)
    {s : ℕ} (u : Fin s → R) (hu : ∀ i, u i ∈ maximalIdeal R) (hu𝒜 : ∀ i, ∃ χ, u i ∈ 𝒜 χ)
    (hlog : ∀ i, ∃ a, δ (u i) = a * u i)
    (ξ : Ξ) (hξ : ∀ χ, ∀ x ∈ 𝒜 χ, δ x ∈ 𝒜 (χ + ξ)) (hT : residueDerivation δ hδ ≠ 0) :
    ξ = 0 ∧ (∀ χ, ∀ w ∈ cotangentQuotientGradedPiece 𝒜 u hu χ, cotangentQuotientConnection δ hδ u hu hlog w ∈ cotangentQuotientGradedPiece 𝒜 u hu χ) ∧
    ∃ (t : ℕ) (χ : Fin t → Ξ) (v : Fin t → CotangentQuotient u hu) (q : Fin t → ℕ)
      (α : ∀ j, Fin (q j) → ResidueField R),
      IsHomogeneousBlockBasis (cotangentQuotientGradedPiece 𝒜 u hu) ξ (cotangentQuotientConnection δ hδ u hu hlog) t χ v q α := by
  have hξ0 := degree_eq_zero_of_residueDerivation_ne_zero 𝒜 hm δ hδ ξ hξ hT
  subst hξ0
  have hstab : ∀ χ, ∀ w ∈ cotangentQuotientGradedPiece 𝒜 u hu χ, cotangentQuotientConnection δ hδ u hu hlog w ∈ cotangentQuotientGradedPiece 𝒜 u hu χ :=
    fun χ w hw => by simpa using cotangentQuotientConnection_mem_gradedPiece 𝒜 hm δ hδ u hu hlog 0 hξ hw
  have := charZero_residueField_of_algebra (R := R) k
  have hint := isInternal_cotangentQuotientGradedPiece 𝒜 hm u hu hu𝒜
  have hcyc : ∀ χ, ∃ (v : cotangentQuotientGradedPiece 𝒜 u hu χ)
      (b : Basis (Fin (finrank (ResidueField R) (cotangentQuotientGradedPiece 𝒜 u hu χ))) (ResidueField R) (cotangentQuotientGradedPiece 𝒜 u hu χ)),
      ∀ i, b i = (restrictStableAddHom (cotangentQuotientConnection δ hδ u hu hlog) (cotangentQuotientGradedPiece 𝒜 u hu χ) (hstab χ))^[(i : ℕ)] v :=
    fun χ => Algebra.cyclicVectorExists (ResidueField R) (cotangentQuotientGradedPiece 𝒜 u hu χ) (residueDerivation δ hδ)
      (restrictStableAddHom _ _ (hstab χ)) hT (fun g m => Subtype.ext (cotangentQuotientConnection_smul δ hδ u hu hlog g (m : CotangentQuotient u hu)))
  choose v b hb using hcyc
  let B := hint.collectedBasis b
  obtain ⟨t, e, hpos, hli, hsp⟩ := exists_fin_reindex_nonempty_fibres
    (fun χ => finrank (ResidueField R) (cotangentQuotientGradedPiece 𝒜 u hu χ)) (⇑B) B.linearIndependent B.span_eq
  have hB : ∀ χ i, B ⟨χ, i⟩ = (⇑(cotangentQuotientConnection δ hδ u hu hlog))^[(i : ℕ)] (v χ : CotangentQuotient u hu) := by
    intro χ i
    simp only [B, DirectSum.IsInternal.collectedBasis_coe, hb, restrictStableAddHom_iterate]
  have hfun : (fun p : Σ j : Fin t, Fin (finrank (ResidueField R) (cotangentQuotientGradedPiece 𝒜 u hu (e j))) =>
      B ⟨e p.1, p.2⟩) = fun p => (⇑(cotangentQuotientConnection δ hδ u hu hlog))^[(p.2 : ℕ)] (v (e p.1) : CotangentQuotient u hu) :=
    funext fun p => hB _ _
  rw [hfun] at hli hsp
  refine ⟨rfl, hstab, t, e, fun j => (v (e j) : CotangentQuotient u hu),
    fun j => finrank (ResidueField R) (cotangentQuotientGradedPiece 𝒜 u hu (e j)),
    fun j i => -((b (e j)).repr ((restrictStableAddHom _ _ (hstab (e j)))^[finrank (ResidueField R)
      (cotangentQuotientGradedPiece 𝒜 u hu (e j))] (v (e j))) i), hpos, fun j => (v (e j)).2, ?_, ?_, hli, hsp⟩
  · intro p
    simp only [smul_zero, add_zero]
    exact iterate_mem_of_mapsTo _ _ (hstab _) _ _ (v (e p.1)).2
  · intro j
    have h1 := congrArg (fun x : cotangentQuotientGradedPiece 𝒜 u hu (e j) => (x : CotangentQuotient u hu))
      ((b (e j)).sum_repr ((restrictStableAddHom _ _ (hstab (e j)))^[finrank (ResidueField R)
        (cotangentQuotientGradedPiece 𝒜 u hu (e j))] (v (e j))))
    simp only [Submodule.coe_sum, Submodule.coe_smul, hb, restrictStableAddHom_iterate] at h1
    simp only [neg_smul, Finset.sum_neg_distrib, neg_neg]
    exact h1.symm

end B1

end Foliation.Curves.LocalToGlobal

namespace Foliation.Curves.LocalToGlobal

open IsLocalRing DirectSum Module

theorem iterate_mem_graded_of_homogeneous {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup ι]
    (N : ι → Submodule K V) (ξ : ι) (f : V → V) (hf : ∀ χ, ∀ w ∈ N χ, f w ∈ N (χ + ξ)) (i : ℕ) :
    ∀ χ, ∀ w ∈ N χ, f^[i] w ∈ N (χ + i • ξ) := by
  induction i with
  | zero => intro χ w hw; simpa using hw
  | succ i ih =>
    intro χ w hw
    rw [Function.iterate_succ_apply']
    have := hf _ _ (ih χ w hw)
    rwa [add_assoc, ← succ_nsmul] at this

section B0

universe u

variable {k : Type*} [Field k] [CharZero k] {R Ξ : Type u} [CommRing R] [Algebra k R]
  [IsLocalRing R] [AddCommGroup Ξ] [DecidableEq Ξ] (𝒜 : Ξ → AddSubgroup R) [GradedRing 𝒜]

noncomputable def derivationCotangentEnd (δ : Derivation k R R) (hδ : ∀ x ∈ maximalIdeal R, δ x ∈ maximalIdeal R)
    (hT : residueDerivation δ hδ = 0) : Module.End (ResidueField R) (CotangentSpace R) where
  toFun := cotangentDerivationMap δ hδ
  map_add' := map_add _
  map_smul' c z := by
    rw [cotangentDerivationMap_smul, hT, Derivation.zero_apply, _root_.zero_smul, zero_add]
    rfl

theorem derivationRestrictMaximalIdeal_iterate_coe (δ : Derivation k R R) (hδ : ∀ x ∈ maximalIdeal R, δ x ∈ maximalIdeal R)
    (N : ℕ) (x : maximalIdeal R) : (((derivationRestrictMaximalIdeal δ hδ)^[N] x : maximalIdeal R) : R) = (⇑δ)^[N] (x : R) := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    rfl

theorem derivationCotangentEnd_pow_toCotangent (δ : Derivation k R R) (hδ : ∀ x ∈ maximalIdeal R, δ x ∈ maximalIdeal R)
    (hT : residueDerivation δ hδ = 0) (N : ℕ) (x : maximalIdeal R) :
    (derivationCotangentEnd δ hδ hT ^ N) ((maximalIdeal R).toCotangent x) =
      (maximalIdeal R).toCotangent ((derivationRestrictMaximalIdeal δ hδ)^[N] x) := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [pow_succ', Module.End.mul_apply, ih, Function.iterate_succ_apply']
    exact cotangentDerivationMap_toCotangent δ hδ _

theorem not_isNilpotent_derivationCotangentEnd (δ : Derivation k R R) (hδ : ∀ x ∈ maximalIdeal R, δ x ∈ maximalIdeal R)
    (hT : residueDerivation δ hδ = 0) (hgood : Statement.RankOne.IsLogCanonical k δ) : ¬ IsNilpotent (derivationCotangentEnd δ hδ hT) := by
  rintro ⟨N, hN⟩
  rcases hgood with ⟨x, hx⟩ | h
  · apply hx
    rw [← residue_eq_zero_iff, ← residueDerivation_residue δ hδ, hT, Derivation.zero_apply]
  · obtain ⟨z, hz, hz2⟩ := h N
    have e := derivationCotangentEnd_pow_toCotangent δ hδ hT N ⟨z, hz⟩
    rw [hN, LinearMap.zero_apply, eq_comm, Ideal.toCotangent_eq_zero, derivationRestrictMaximalIdeal_iterate_coe] at e
    exact hz2 e

theorem exists_homogeneousBlockBasis_of_residueDerivation_eq_zero [IsNoetherianRing R] (hm : ∀ χ ≠ 0, ∀ x ∈ 𝒜 χ, x ∈ maximalIdeal R)
    (δ : Derivation k R R) (hδ : ∀ x ∈ maximalIdeal R, δ x ∈ maximalIdeal R)
    {s : ℕ} (u : Fin s → R) (hu : ∀ i, u i ∈ maximalIdeal R) (hu𝒜 : ∀ i, ∃ χ, u i ∈ 𝒜 χ)
    (a : Fin s → R) (hlogA : ∀ i, δ (u i) = a i * u i)
    (hli : LinearIndependent (ResidueField R) fun i => (maximalIdeal R).toCotangent ⟨u i, hu i⟩)
    (ξ : Ξ) (hξ : ∀ χ, ∀ x ∈ 𝒜 χ, δ x ∈ 𝒜 (χ + ξ)) (hT : residueDerivation δ hδ = 0)
    (hgood : Statement.RankOne.IsLogCanonical k δ) :
    (∀ (c : ResidueField R) (w : CotangentQuotient u hu), cotangentQuotientConnection δ hδ u hu (fun i => ⟨a i, hlogA i⟩) (c • w) =
      c • cotangentQuotientConnection δ hδ u hu (fun i => ⟨a i, hlogA i⟩) w) ∧
    ∃ (t : ℕ) (χ : Fin t → Ξ) (v : Fin t → CotangentQuotient u hu) (q : Fin t → ℕ)
      (α : ∀ j, Fin (q j) → ResidueField R),
      IsHomogeneousBlockBasis (cotangentQuotientGradedPiece 𝒜 u hu) ξ (cotangentQuotientConnection δ hδ u hu (fun i => ⟨a i, hlogA i⟩)) t χ v q α ∧
      ((∃ i, residue R (a i) ≠ 0) ∨ ∃ j i, α j i ≠ 0) := by
  have hlog : ∀ i, ∃ a, δ (u i) = a * u i := fun i => ⟨a i, hlogA i⟩
  let uc : Fin s → CotangentSpace R := fun i => (maximalIdeal R).toCotangent ⟨u i, hu i⟩
  let f := derivationCotangentEnd δ hδ hT
  have hfu : ∀ i, f (uc i) = residue R (a i) • uc i := by
    intro i
    show cotangentDerivationMap δ hδ _ = _
    rw [cotangentDerivationMap_toCotangent, residue_smul_toCotangent]
    congr 1
    ext
    simp [derivationRestrictMaximalIdeal, hlogA]
  let g : Module.End (ResidueField R) (CotangentQuotient u hu) :=
    (Submodule.span (ResidueField R) (Set.range uc)).mapQ _ f
      (Foliation.Curves.LocalToGlobal.eigen_span_stable f uc _ hfu)
  have hg : ∀ w, g w = cotangentQuotientConnection δ hδ u hu hlog w := by
    intro w
    obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ w
    rw [Submodule.mkQ_apply, cotangentQuotientConnection_mk]
    exact Submodule.mapQ_apply _ _ _ z
  have hgf : ⇑g = ⇑(cotangentQuotientConnection δ hδ u hu hlog) := funext hg
  have hgiter : ∀ (j : ℕ) w, (g ^ j) w = (⇑(cotangentQuotientConnection δ hδ u hu hlog))^[j] w := by
    intro j w
    rw [Module.End.pow_apply, hgf]
  have hint := isInternal_cotangentQuotientGradedPiece 𝒜 hm u hu hu𝒜
  have hhom : ∀ χ, ∀ x ∈ cotangentQuotientGradedPiece 𝒜 u hu χ, g x ∈ cotangentQuotientGradedPiece 𝒜 u hu (χ + ξ) := fun χ x hx => by
    rw [hg]; exact cotangentQuotientConnection_mem_gradedPiece 𝒜 hm δ hδ u hu hlog ξ hξ hx
  obtain ⟨t, χ, v, q, hv, hq, hr, hl, hs⟩ :=
    gradedCyclicDecompositionExists (ResidueField R) (CotangentQuotient u hu) Ξ (cotangentQuotientGradedPiece 𝒜 u hu) hint ξ g hhom
  choose c hc using fun j => (Submodule.mem_span_range_iff_exists_fun _).mp (hr j)
  have hrel : ∀ j, (g ^ q j) (v j) = -∑ i, (-c j i) • (g ^ (i : ℕ)) (v j) := by
    intro j
    simp only [neg_smul, Finset.sum_neg_distrib, neg_neg]
    exact (hc j).symm
  have hfam : (fun p : Σ j, Fin (q j) => (g ^ (p.2 : ℕ)) (v p.1)) =
      fun p => (⇑(cotangentQuotientConnection δ hδ u hu hlog))^[(p.2 : ℕ)] (v p.1) := funext fun p => hgiter _ _
  refine ⟨fun c w => by rw [← hg, ← hg, map_smul], t, χ, v, q, fun j i => -c j i,
    ⟨hq, hv, ?_, ?_, hfam ▸ hl, hfam ▸ hs⟩, ?_⟩
  · intro p
    exact iterate_mem_graded_of_homogeneous _ ξ _ (fun χ w hw => cotangentQuotientConnection_mem_gradedPiece 𝒜 hm δ hδ u hu hlog ξ hξ hw) _ _ _
      (hv p.1)
  · intro j
    rw [← hgiter, hrel j]
    simp only [hgiter]
  · refine Foliation.Curves.LocalToGlobal.exists_ne_zero_of_not_isNilpotent f uc hli _ hfu v q (fun j i => -c j i)
      (fun j => hl.comp (Sigma.mk j) sigma_mk_injective) hrel ?_ (not_isNilpotent_derivationCotangentEnd δ hδ hT hgood)
    refine eq_top_iff.mpr (le_trans hs.symm.le (Submodule.span_le.mpr ?_))
    rintro _ ⟨⟨j, i⟩, rfl⟩
    exact (le_iSup (fun j => Submodule.span (ResidueField R)
      (Set.range (Foliation.Curves.LocalToGlobal.krylovFamily g (v j) (q j)))) j) (Submodule.subset_span ⟨i, rfl⟩)

end B0

end Foliation.Curves.LocalToGlobal

namespace Foliation.Curves.LocalToGlobal

open IsLocalRing DirectSum Module

section Lift

variable {R Ξ : Type*} [CommRing R] [IsLocalRing R] [AddCommGroup Ξ] [DecidableEq Ξ]
  (𝒜 : Ξ → AddSubgroup R) [GradedRing 𝒜]

theorem finrank_Nsp_add [IsNoetherianRing R] {s : ℕ} (u : Fin s → R) (hu : ∀ i, u i ∈ maximalIdeal R)
    (hli : LinearIndependent (ResidueField R) fun i => (maximalIdeal R).toCotangent ⟨u i, hu i⟩) :
    finrank (ResidueField R) (CotangentQuotient u hu) + s = finrank (ResidueField R) (CotangentSpace R) := by
  have h1 := Submodule.finrank_quotient_add_finrank (cotangentSpanOfFamily u hu)
  rw [cotangentSpanOfFamily, finrank_span_eq_card hli, Fintype.card_fin] at h1
  exact h1

theorem exists_homogeneous_lift_of_Nsp_basis [IsNoetherianRing R] (hm : ∀ χ ≠ 0, ∀ x ∈ 𝒜 χ, x ∈ maximalIdeal R)
    {s : ℕ} (u : Fin s → R) (hu : ∀ i, u i ∈ maximalIdeal R)
    (hli : LinearIndependent (ResidueField R) fun i => (maximalIdeal R).toCotangent ⟨u i, hu i⟩)
    {ι' : Type*} [Fintype ι'] (χ : ι' → Ξ) (w : ι' → CotangentQuotient u hu) (hw : ∀ p, w p ∈ cotangentQuotientGradedPiece 𝒜 u hu (χ p))
    (hwli : LinearIndependent (ResidueField R) w)
    (hwsp : Submodule.span (ResidueField R) (Set.range w) = ⊤) :
    ∃ y : ι' → maximalIdeal R, (∀ p, (y p : R) ∈ 𝒜 (χ p)) ∧ (∀ p, toCotangentQuotient u hu (y p) = w p) ∧
      Ideal.span (Set.range u ∪ Set.range fun p => (y p : R)) = maximalIdeal R ∧
      LinearIndependent (ResidueField R)
        (Sum.elim (fun i => (maximalIdeal R).toCotangent ⟨u i, hu i⟩)
          (fun p => (maximalIdeal R).toCotangent (y p))) ∧
      Submodule.span (ResidueField R) (Set.range (Sum.elim
        (fun i => (maximalIdeal R).toCotangent ⟨u i, hu i⟩)
        (fun p => (maximalIdeal R).toCotangent (y p)))) = ⊤ := by
  classical
  choose y hy𝒜 hyw using fun p => (mem_cotangentQuotientGradedPiece_iff 𝒜 hm u hu (χ p) (w p)).mp (hw p)
  set F := Sum.elim (fun i => (maximalIdeal R).toCotangent ⟨u i, hu i⟩)
    (fun p => (maximalIdeal R).toCotangent (y p)) with hF
  have hsp : Submodule.span (ResidueField R) (Set.range F) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz : Submodule.Quotient.mk (p := cotangentSpanOfFamily u hu) z ∈ Submodule.span (ResidueField R) (Set.range w) := by
      rw [hwsp]; trivial
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hz
    have e1 : Submodule.Quotient.mk (p := cotangentSpanOfFamily u hu)
        (z - ∑ p, c p • (maximalIdeal R).toCotangent (y p)) = 0 := by
      have h3 : Submodule.Quotient.mk (p := cotangentSpanOfFamily u hu)
          (∑ p, c p • (maximalIdeal R).toCotangent (y p)) = ∑ p, c p • w p := by
        rw [← Submodule.mkQ_apply, map_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [map_smul, Submodule.mkQ_apply, ← hyw p, toCotangentQuotient_apply]
      rw [Submodule.Quotient.mk_sub, h3, hc, sub_self]
    rw [Submodule.Quotient.mk_eq_zero] at e1
    have hU : cotangentSpanOfFamily u hu ≤ Submodule.span (ResidueField R) (Set.range F) := by
      apply Submodule.span_mono
      rintro _ ⟨i, rfl⟩
      exact ⟨Sum.inl i, rfl⟩
    have h2 : ∑ p, c p • (maximalIdeal R).toCotangent (y p) ∈
        Submodule.span (ResidueField R) (Set.range F) :=
      Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr p, rfl⟩)
    have := Submodule.add_mem _ (hU e1) h2
    rwa [sub_add_cancel] at this
  have hwb := Basis.mk hwli hwsp.ge
  have hcard : Fintype.card (Fin s ⊕ ι') = finrank (ResidueField R) (CotangentSpace R) := by
    rw [Fintype.card_sum, Fintype.card_fin, ← finrank_Nsp_add u hu hli,
      finrank_eq_card_basis hwb, add_comm]
  have hliF : LinearIndependent (ResidueField R) F :=
    linearIndependent_of_top_le_span_of_card_eq_finrank hsp.ge hcard
  refine ⟨y, hy𝒜, hyw, ?_, hliF, hsp⟩

  let G : Fin s ⊕ ι' → maximalIdeal R := Sum.elim (fun i => ⟨u i, hu i⟩) y
  have hG : (maximalIdeal R).toCotangent '' Set.range G = Set.range F := by
    rw [← Set.range_comp]
    congr 1
    funext p
    rcases p with i | p <;> rfl
  have hspR : Submodule.span R (Set.range G) = ⊤ := by
    rw [← CotangentSpace.span_image_eq_top_iff, hG, hsp]
  have hval : Subtype.val '' Set.range G = Set.range u ∪ Set.range fun p => (y p : R) := by
    rw [← Set.range_comp, ← Set.Sum.elim_range]
    congr 1
    funext p
    rcases p with i | p <;> rfl
  have := Submodule.span_image (s := Set.range G) (maximalIdeal R).subtype
  rw [hspR, Submodule.map_subtype_top] at this
  rw [← hval]
  exact this

theorem exists_homogeneous_regular_completion [IsNoetherianRing R] [Fintype Ξ] (hm : ∀ χ ≠ 0, ∀ x ∈ 𝒜 χ, x ∈ maximalIdeal R)
    {s : ℕ} (u : Fin s → R) (hu : ∀ i, u i ∈ maximalIdeal R) (hu𝒜 : ∀ i, ∃ χ, u i ∈ 𝒜 χ)
    (hli : LinearIndependent (ResidueField R) fun i => (maximalIdeal R).toCotangent ⟨u i, hu i⟩) :
    ∃ (t : ℕ) (χ : Fin t → Ξ) (y : Fin t → maximalIdeal R), (∀ j, (y j : R) ∈ 𝒜 (χ j)) ∧
      s + t = finrank (ResidueField R) (CotangentSpace R) ∧
      Ideal.span (Set.range u ∪ Set.range fun j => (y j : R)) = maximalIdeal R ∧
      LinearIndependent (ResidueField R)
        (Sum.elim (fun i => (maximalIdeal R).toCotangent ⟨u i, hu i⟩)
          (fun j => (maximalIdeal R).toCotangent (y j))) := by
  classical
  have hint := isInternal_cotangentQuotientGradedPiece 𝒜 hm u hu hu𝒜
  let B := hint.collectedBasis fun χ => Module.finBasis (ResidueField R) (cotangentQuotientGradedPiece 𝒜 u hu χ)
  let e := Fintype.equivFin (Σ χ, Fin (finrank (ResidueField R) (cotangentQuotientGradedPiece 𝒜 u hu χ)))
  let B' := B.reindex e
  have hmem : ∀ j, B' j ∈ cotangentQuotientGradedPiece 𝒜 u hu (e.symm j).1 := by
    intro j
    rw [Basis.reindex_apply]
    exact hint.collectedBasis_mem _ _
  obtain ⟨y, hy𝒜, -, hspan, hliF, -⟩ := exists_homogeneous_lift_of_Nsp_basis 𝒜 hm u hu hli (fun j => (e.symm j).1) (⇑B') hmem
    B'.linearIndependent B'.span_eq
  refine ⟨_, fun j => (e.symm j).1, y, hy𝒜, ?_, hspan, hliF⟩
  rw [← finrank_Nsp_add u hu hli, finrank_eq_card_basis B', Fintype.card_fin, add_comm]

end Lift

end Foliation.Curves.LocalToGlobal
