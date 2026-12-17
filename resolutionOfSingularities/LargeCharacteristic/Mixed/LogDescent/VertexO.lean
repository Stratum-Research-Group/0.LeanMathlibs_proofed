import LargeCharacteristic.Mixed.LogGerm.Drop
import LargeCharacteristic.Mixed.LogDescent.Steps
import LargeCharacteristic.Mixed.LogDescent.GenericLogDefs
import LargeCharacteristic.Mixed.ExcellentFiniteType
import LargeCharacteristic.Excellent.FiniteTypeStable
import LargeCharacteristic.Foundations.CompletionQuotient

noncomputable section

universe u

open scoped ENNReal Classical

open IsLocalRing

namespace LargeCharacteristic.Mixed

section VertexIdeal

variable {O : Type u} [CommRing O] [IsLocalRing O] {s m a : ℕ} (x : Fin m → O) (Y : Fin a → O)
  (e : Fin s → O) (N : ℕ) (nY : Fin a → ℕ) (nE : Fin s → ℕ)

private theorem logVertexO_coeff_monomial_mem (l₀ l : Fin 1 → ℤ) {c : O}
    (hc : c ∈ maximalIdeal O) : (Laurent.monomial l₀ c).coeff l ∈ maximalIdeal O := by
  simp only [Laurent.monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs
  · exact hc
  · exact zero_mem _

private theorem logVertexO_coeff_neg (hx : ∀ i, x i ∈ maximalIdeal O)
    (hY : ∀ j, Y j ∈ maximalIdeal O) (he : ∀ j, e j ∈ maximalIdeal O)
    (z : logVertexAlgebra x Y e N nY nE) :
    ∀ l : Fin 1 → ℤ, l 0 < 0 → (z : Laurent O 1).coeff l ∈ maximalIdeal O := by
  obtain ⟨z, hz⟩ := z
  show ∀ l : Fin 1 → ℤ, l 0 < 0 → z.coeff l ∈ maximalIdeal O
  induction hz using Algebra.adjoin_induction with
  | mem g hg =>
    intro l hl
    rcases hg with ((hg | ⟨i, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩
    · rw [Set.mem_singleton_iff] at hg
      subst hg
      simp only [Laurent.tau, Laurent.monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs with h
      · exfalso
        have h0 := congrFun h 0
        simp at h0
        omega
      · exact zero_mem _
    · exact logVertexO_coeff_monomial_mem _ _ (hx i)
    · exact logVertexO_coeff_monomial_mem _ _ (hY j)
    · exact logVertexO_coeff_monomial_mem _ _ (he j)
  | algebraMap r =>
    intro l hl
    rw [AddMonoidAlgebra.coe_algebraMap]
    simp only [Function.comp_apply, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with h
    · exfalso
      have h0 := congrFun h 0
      simp at h0
      omega
    · exact zero_mem _
  | add f g _ _ hf hg =>
    intro l hl
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    exact add_mem (hf l hl) (hg l hl)
  | mul f g _ _ hf hg =>
    intro l hl
    rw [AddMonoidAlgebra.coeff_mul]
    simp only [Finsupp.sum]
    refine Ideal.sum_mem _ fun l₁ _ => Ideal.sum_mem _ fun l₂ _ => ?_
    split_ifs with h
    · have h0 : l₁ 0 + l₂ 0 = l 0 := by
        have := congrFun h 0
        simpa using this
      rcases lt_or_ge (l₁ 0) 0 with h1 | h1
      · exact Ideal.mul_mem_right _ _ (hf l₁ h1)
      · exact Ideal.mul_mem_left _ _ (hg l₂ (by omega))
    · exact zero_mem _

private theorem logVertexO_coeff_zero_mem (hx : ∀ i, x i ∈ maximalIdeal O)
    (hY : ∀ j, Y j ∈ maximalIdeal O) (he : ∀ j, e j ∈ maximalIdeal O)
    (w : logVertexAlgebra x Y e N nY nE) (hw : w ∈ logVertexIdeal x Y e N nY nE) :
    (w : Laurent O 1).coeff 0 ∈ maximalIdeal O := by
  let P : logVertexAlgebra x Y e N nY nE → Prop := fun w =>
    ∀ r : logVertexAlgebra x Y e N nY nE, ((r * w : logVertexAlgebra x Y e N nY nE) : Laurent O 1).coeff 0 ∈
      maximalIdeal O
  have hmono : ∀ (l₀ : Fin 1 → ℤ) (c : O) (hmem : Laurent.monomial l₀ c ∈ logVertexAlgebra x Y e N nY nE),
      (0 < l₀ 0 ∨ c ∈ maximalIdeal O) → P ⟨_, hmem⟩ := by
    intro l₀ c hmem hl r
    show ((r : Laurent O 1) * AddMonoidAlgebra.single l₀ c).coeff 0 ∈ maximalIdeal O
    rw [AddMonoidAlgebra.coeff_mul_single_apply]
    rcases hl with hl | hl
    · refine Ideal.mul_mem_right _ _ (logVertexO_coeff_neg x Y e N nY nE hx hY he r _ ?_)
      simp
      omega
    · exact Ideal.mul_mem_left _ _ hl
  have hspan : ∀ (S : Set (logVertexAlgebra x Y e N nY nE)), (∀ g ∈ S, P g) →
      ∀ w ∈ Ideal.span S, P w := by
    intro S hS w hw
    induction hw using Submodule.span_induction with
    | mem g hg => exact hS g hg
    | zero => intro r; simp
    | add f g _ _ hf hg =>
      intro r
      rw [mul_add, Subalgebra.coe_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
      exact add_mem (hf r) (hg r)
    | smul c f _ hf =>
      intro r
      rw [smul_eq_mul, ← mul_assoc]
      exact hf (r * c)
  have hP : P w := by
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hw
    intro r
    rw [mul_add, Subalgebra.coe_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    refine add_mem ?_ ?_
    · refine hspan _ ?_ u hu r
      rintro _ ⟨c, hc, rfl⟩
      exact hmono 0 c ((logVertexAlgebra x Y e N nY nE).algebraMap_mem c) (Or.inr hc)
    · refine hspan _ ?_ v hv r
      intro g hg
      rcases hg with ((hg | ⟨i, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩
      · rw [Set.mem_singleton_iff] at hg
        subst hg
        exact hmono _ 1 _ (Or.inl (by simp))
      · exact hmono _ (x i) _ (Or.inr (hx i))
      · exact hmono _ (Y j) _ (Or.inr (hY j))
      · exact hmono _ (e j) _ (Or.inr (he j))
  have := hP 1
  rwa [one_mul] at this

theorem logVertexO_le_vertexIdeal (hx : ∀ i, x i ∈ maximalIdeal O)
    (hY : ∀ j, Y j ∈ maximalIdeal O) (he : ∀ j, e j ∈ maximalIdeal O)
    (q : Ideal (logVertexAlgebra x Y e N nY nE)) [hqp : q.IsPrime]
    (hq : ∀ z ∈ q, algebraMap O (logVertexAlgebra x Y e N nY nE)
      ((z : Laurent O 1).coeff 0) ∈ q) :
    q ≤ logVertexIdeal x Y e N nY nE := by
  have hmax := logVertexIdeal_isMaximal x Y e N nY nE hx hY he
  by_contra hle
  have hlt : logVertexIdeal x Y e N nY nE < q ⊔ logVertexIdeal x Y e N nY nE :=
    lt_of_le_of_ne le_sup_right (fun h => hle (h ▸ le_sup_left))
  have htop := hmax.1.2 _ hlt
  have h1 : (1 : logVertexAlgebra x Y e N nY nE) ∈ q ⊔ logVertexIdeal x Y e N nY nE :=
    htop ▸ Submodule.mem_top
  obtain ⟨z, hz, w, hw, hzw⟩ := Submodule.mem_sup.mp h1
  have hcoeff : (z : Laurent O 1).coeff 0 + (w : Laurent O 1).coeff 0 = 1 := by
    have := congrArg (fun t : logVertexAlgebra x Y e N nY nE => (t : Laurent O 1).coeff 0) hzw
    simp only [Subalgebra.coe_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      OneMemClass.coe_one] at this
    rw [this, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
  have hz0 : (z : Laurent O 1).coeff 0 ∈ maximalIdeal O := by
    by_contra hc
    have hu : IsUnit ((z : Laurent O 1).coeff 0) := by
      by_contra hu
      exact hc ((IsLocalRing.mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr hu))
    exact hqp.ne_top (Ideal.eq_top_of_isUnit_mem _ (hq z hz) (hu.map _))
  have hw0 := logVertexO_coeff_zero_mem x Y e N nY nE hx hY he w hw
  have h1m : (1 : O) ∈ maximalIdeal O := hcoeff ▸ add_mem hz0 hw0
  exact (maximalIdeal.isMaximal O).ne_top ((Ideal.eq_top_iff_one _).mpr h1m)

end VertexIdeal

section Algebra

variable {O : Type u} [CommRing O] {m a : ℕ} {ι : Type} (x : Fin m → O) (Y : Fin a → O)
  (e : ι → O) (N : ℕ) (nY : Fin a → ℕ) (nE : ι → ℕ)

theorem logVertexO_algebraMap_e (j : ι) :
    algebraMap O (logVertexAlgebra x Y e N nY nE) (e j) =
      logVertexE x Y e N nY nE j * logVertexT x Y e N nY nE ^ nE j := by
  apply Subtype.ext
  rw [Subalgebra.coe_algebraMap, Subalgebra.coe_mul, SubmonoidClass.coe_pow]
  show algebraMap O (Laurent O 1) (e j) =
    Laurent.monomial (fun _ => -(nE j : ℤ)) (e j) * Laurent.tau 0 ^ nE j
  rw [Laurent.monomial, Laurent.tau, Laurent.monomial, AddMonoidAlgebra.single_pow,
    AddMonoidAlgebra.single_mul_single, one_pow, mul_one, AddMonoidAlgebra.coe_algebraMap,
    Function.comp_apply]
  congr 1
  · funext i
    fin_cases i
    simp

theorem logVertexO_finiteType [Finite ι] :
    Algebra.FiniteType O (logVertexAlgebra x Y e N nY nE) := by
  have hfin : (({Laurent.tau 0} ∪
      Set.range (fun i => Laurent.monomial (fun _ => -(N : ℤ)) (x i)) ∪
      Set.range (fun j => Laurent.monomial (fun _ => -(nY j : ℤ)) (Y j)) ∪
      Set.range (fun j => Laurent.monomial (fun _ => -(nE j : ℤ)) (e j))) :
        Set (Laurent O 1)).Finite :=
    (((Set.finite_singleton _).union (Set.finite_range _)).union (Set.finite_range _)).union
      (Set.finite_range _)
  exact (Subalgebra.fg_iff_finiteType _).mp ⟨hfin.toFinset, by rw [Set.Finite.coe_toFinset]; rfl⟩

end Algebra

section Transport

theorem logVertexO_logLocal_reindex {p₀ d : ℕ} {R : Type u} [CommRing R] [IsLocalRing R]
    {ι ι' : Type} [Fintype ι] [Fintype ι'] (e : ι → R) (σ : ι' ≃ ι) (h : LogLocal p₀ d R e) :
    LogLocal p₀ d R (e ∘ σ) where
  isDomain := h.isDomain
  excellent := h.excellent
  dim_le := h.dim_le
  nonempty := ⟨σ.symm (Classical.choice h.nonempty)⟩
  infinite_residueField := h.infinite_residueField
  prime_residueChar := h.prime_residueChar
  le_residueChar := h.le_residueChar
  residueChar_mem := fun j => h.residueChar_mem (σ j)
  mem_maximalIdeal := fun j => h.mem_maximalIdeal (σ j)
  dim_quotient := by
    rw [σ.surjective.range_comp e, Fintype.card_congr σ]
    exact h.dim_quotient

theorem logVertexO_logLocal_ringEquiv {p₀ d : ℕ} {R R' : Type u} [CommRing R] [IsLocalRing R]
    [CommRing R'] [IsLocalRing R'] {ι : Type} [Fintype ι] (e : ι → R) (φ : R ≃+* R')
    (h : LogLocal p₀ d R e) : LogLocal p₀ d R' (fun j => φ (e j)) := by
  have := h.isDomain
  have hchar : ringChar (ResidueField R') = ringChar (ResidueField R) := by
    have : CharP (ResidueField R) (ringChar (ResidueField R)) := ringChar.charP _
    have : CharP (ResidueField R') (ringChar (ResidueField R)) :=
      charP_of_injective_ringHom (f := (ResidueField.mapEquiv φ).toRingHom)
        (ResidueField.mapEquiv φ).injective _
    exact ringChar.eq _ _
  have hspan : Ideal.span (Set.range (fun j => φ (e j))) =
      (Ideal.span (Set.range e)).map (φ : R →+* R') := by
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  refine ⟨φ.symm.injective.isDomain (f := (φ.symm : R' →+* R)), ?_, ?_, h.nonempty, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · let _ : Algebra R R' := (φ : R →+* R').toAlgebra
    have : Algebra.FiniteType R R' := RingHom.FiniteType.of_surjective (φ : R →+* R') φ.surjective
    exact excellentFiniteType_isExcellentRing h.excellent
  · rw [← ringKrullDim_eq_of_ringEquiv φ]
    exact h.dim_le
  · have := h.infinite_residueField
    exact Infinite.of_injective _ (ResidueField.mapEquiv φ).injective
  · rw [hchar]; exact h.prime_residueChar
  · rw [hchar]; exact h.le_residueChar
  · intro j
    rw [hchar]
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (h.residueChar_mem j)
    refine Ideal.mem_span_singleton'.mpr ⟨φ c, ?_⟩
    rw [← map_mul, hc, map_natCast]
  · intro j
    refine (IsLocalRing.mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr fun hu => ?_)
    exact mem_nonunits_iff.mp ((IsLocalRing.mem_maximalIdeal _).mp (h.mem_maximalIdeal j))
      ((isUnit_map_iff φ _).mp hu)
  · rw [hspan, ← ringKrullDim_eq_of_ringEquiv (Ideal.quotientEquiv _ _ φ rfl),
      ← ringKrullDim_eq_of_ringEquiv φ]
    exact h.dim_quotient

theorem logVertexO_dim_quotient_completion {R : Type u} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] {ι : Type} [Fintype ι] (F : ι → R) (hF : ∀ j, F j ∈ maximalIdeal R) :
    ringKrullDim (logCompletion R ⧸ Ideal.span (Set.range (logOFamily R F))) =
      ringKrullDim (R ⧸ Ideal.span (Set.range F)) := by
  set I := Ideal.span (Set.range F) with hI
  have hIm : I ≤ maximalIdeal R := by
    rw [hI, Ideal.span_le]; rintro _ ⟨j, rfl⟩; exact hF j
  have hItop : I ≠ ⊤ := fun h => (maximalIdeal.isMaximal R).ne_top (top_le_iff.1 (h ▸ hIm))
  have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.2 hItop
  have : IsLocalRing (R ⧸ I) := IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
  have hK : (maximalIdeal R).map (Ideal.Quotient.mk I) = maximalIdeal (R ⧸ I) :=
    IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective
  obtain ⟨φ, -⟩ := completionQuotient_exists_ringEquiv (Ideal.Quotient.mk I)
    Ideal.Quotient.mk_surjective (maximalIdeal R) (maximalIdeal (R ⧸ I)) hK
  rw [Ideal.mk_ker, logOFamily_span_eq] at φ
  rw [ringKrullDim_eq_of_ringEquiv φ, Excellent.completionFacts_ringKrullDim]

end Transport

section VertexRing

variable {O : Type u} [CommRing O] [IsLocalRing O] {s m a : ℕ} (x : Fin m → O) (Y : Fin a → O)
  (e : Fin s → O) (N : ℕ) (nY : Fin a → ℕ) (nE : Fin s → ℕ)

def logVertexO_gens : Fin (s + 1) → logVertexAlgebra x Y e N nY nE :=
  Fin.cons (logVertexT x Y e N nY nE) (logVertexE x Y e N nY nE)

def logVertexO_family [(logVertexIdeal x Y e N nY nE).IsPrime] :
    Fin (s + 1) → Localization.AtPrime (logVertexIdeal x Y e N nY nE) :=
  fun k => algebraMap _ _ (logVertexO_gens x Y e N nY nE k)

theorem logVertexO_logOFamily [(logVertexIdeal x Y e N nY nE).IsPrime] :
    logOFamily (Localization.AtPrime (logVertexIdeal x Y e N nY nE))
        (logVertexO_family x Y e N nY nE) =
      logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE) ∘
        (Fintype.equivFin (Fin (s + 1))).symm := by
  funext k
  simp only [logOFamily, logVertexO_family, Function.comp_apply]
  generalize (Fintype.equivFin (Fin (s + 1))).symm k = j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [logVertexO_gens, logDropFamily]
  · simp [logVertexO_gens, logDropFamily]

theorem logVertexO_gens_mem (k : Fin (s + 1)) :
    logVertexO_gens x Y e N nY nE k ∈ logVertexIdeal x Y e N nY nE := by
  refine Fin.cases ?_ (fun j => ?_) k
  · simp only [logVertexO_gens, Fin.cons_zero]
    exact Ideal.mem_sup_right (Ideal.subset_span (Or.inl (Or.inl (Or.inl rfl))))
  · simp only [logVertexO_gens, Fin.cons_succ]
    exact Ideal.mem_sup_right (Ideal.subset_span (Or.inr ⟨j, rfl⟩))

theorem logVertexO_natCast_mem (p : ℕ) (hp : ∀ j, (p : O) ∈ Ideal.span {e j})
    (hpos : ∃ j, 0 < nE j) (k : Fin (s + 1)) :
    (p : logVertexAlgebra x Y e N nY nE) ∈ Ideal.span {logVertexO_gens x Y e N nY nE k} := by
  have key : ∀ j, ∃ c : logVertexAlgebra x Y e N nY nE,
      c * (logVertexE x Y e N nY nE j * logVertexT x Y e N nY nE ^ nE j) = (p : _) := by
    intro j
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (hp j)
    exact ⟨algebraMap O _ c, by rw [← logVertexO_algebraMap_e, ← map_mul, hc, map_natCast]⟩
  refine Fin.cases ?_ (fun j => ?_) k
  · obtain ⟨j₀, hj₀⟩ := hpos
    obtain ⟨c, hc⟩ := key j₀
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hj₀.ne'
    simp only [logVertexO_gens, Fin.cons_zero]
    refine Ideal.mem_span_singleton'.mpr
      ⟨c * logVertexE x Y e N nY nE j₀ * logVertexT x Y e N nY nE ^ n, ?_⟩
    rw [← hc, hn, pow_succ]
    ring
  · obtain ⟨c, hc⟩ := key j
    simp only [logVertexO_gens, Fin.cons_succ]
    refine Ideal.mem_span_singleton'.mpr ⟨c * logVertexT x Y e N nY nE ^ nE j, ?_⟩
    rw [← hc]
    ring

theorem logVertexO_logLocal {p₀ d : ℕ} (hO : LogLocal p₀ d O e) (hpos : ∃ j, 0 < nE j)
    [(logVertexIdeal x Y e N nY nE).IsPrime]
    [IsNoetherianRing (Localization.AtPrime (logVertexIdeal x Y e N nY nE))]
    (hG : IsLogGerm (logCompletion (Localization.AtPrime (logVertexIdeal x Y e N nY nE)))
      (logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE)) p₀ (d + 2)) :
    LogLocal p₀ d (Localization.AtPrime (logVertexIdeal x Y e N nY nE))
      (logVertexO_family x Y e N nY nE) := by
  have := hO.isDomain
  have hNO : IsNoetherianRing O := hO.excellent.1
  have := logVertexO_finiteType x Y e N nY nE
  have hmem : ∀ z : logVertexAlgebra x Y e N nY nE,
      algebraMap _ (Localization.AtPrime (logVertexIdeal x Y e N nY nE)) z ∈
        maximalIdeal (Localization.AtPrime (logVertexIdeal x Y e N nY nE)) ↔
      z ∈ logVertexIdeal x Y e N nY nE :=
    fun z => IsLocalization.AtPrime.to_map_mem_maximal_iff _ _ z
  let f : O →+* Localization.AtPrime (logVertexIdeal x Y e N nY nE) :=
    (algebraMap (logVertexAlgebra x Y e N nY nE) _).comp (algebraMap O _)
  have hfm : ∀ c ∈ maximalIdeal O, f c ∈
      maximalIdeal (Localization.AtPrime (logVertexIdeal x Y e N nY nE)) := fun c hc =>
    (hmem _).mpr (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hc))
  have : IsLocalHom f := ⟨fun c hc => by
    by_contra hc'
    exact mem_nonunits_iff.mp ((IsLocalRing.mem_maximalIdeal _).mp
      (hfm c ((IsLocalRing.mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr hc')))) hc⟩
  have hchar : ringChar (ResidueField (Localization.AtPrime (logVertexIdeal x Y e N nY nE))) =
      ringChar (ResidueField O) := by
    have : CharP (ResidueField O) (ringChar (ResidueField O)) := ringChar.charP _
    have : CharP (ResidueField (Localization.AtPrime (logVertexIdeal x Y e N nY nE)))
        (ringChar (ResidueField O)) :=
      charP_of_injective_ringHom (f := ResidueField.map f) (ResidueField.map f).injective _
    exact ringChar.eq _ _
  obtain ⟨n, hn, hdimn, -⟩ := hG.equidimensional
  have hdimR : ringKrullDim (Localization.AtPrime (logVertexIdeal x Y e N nY nE)) = n := by
    rw [← Excellent.completionFacts_ringKrullDim]
    exact hdimn
  have hgm : ∀ k, logVertexO_family x Y e N nY nE k ∈
      maximalIdeal (Localization.AtPrime (logVertexIdeal x Y e N nY nE)) :=
    fun k => (hmem _).mpr (logVertexO_gens_mem x Y e N nY nE _)
  refine ⟨inferInstance, Excellent.isExcellentRing_localization
    (logVertexIdeal x Y e N nY nE).primeCompl _
    (excellentFiniteType_isExcellentRing (R := O) hO.excellent), ?_, ⟨0⟩, ?_, ?_, ?_, ?_, hgm, ?_⟩
  · rw [hdimR]
    exact_mod_cast (show n ≤ d + 1 by omega)
  · have := hO.infinite_residueField
    exact Infinite.of_injective _ (ResidueField.map f).injective
  · rw [hchar]; exact hO.prime_residueChar
  · rw [hchar]; exact hO.le_residueChar
  · intro k
    rw [hchar]
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp
      (logVertexO_natCast_mem x Y e N nY nE _ hO.residueChar_mem hpos k)
    refine Ideal.mem_span_singleton'.mpr ⟨algebraMap _ _ c, ?_⟩
    rw [logVertexO_family, ← map_mul, hc, map_natCast]
  · have hd := hG.dim_quotient
    have hr : Set.range (logOFamily _ (logVertexO_family x Y e N nY nE)) =
        Set.range (logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE)) := by
      rw [logVertexO_logOFamily]
      exact (Fintype.equivFin _).symm.surjective.range_comp _
    rw [← hr, logVertexO_dim_quotient_completion _ hgm,
      Excellent.completionFacts_ringKrullDim] at hd
    rw [Fintype.card_fin]
    exact hd

end VertexRing

def LogVertexODeltaProp {d : ℕ} (gau : Gauge (d + 2)) (p₀ : ℕ) : Prop :=
  ∀ (O : Type u) [CommRing O] [IsLocalRing O] {ι : Type} [Fintype ι] (e : ι → O),
    LogLocal p₀ d O e → 1 < logOMu O e → logOWeights gau O e ≠ 0 →
      (logOCentre gau O e).IsPrime ∧ (∀ j, e j ∈ logOCentre gau O e ↔ 0 < logOWeights gau O e j) ∧
      (∀ r : ℝ, 0 < r → r ≤ 1 → ∀ s g : O, s ∉ logOCentre gau O e → s * g ∈ logOIdeal gau O e r →
        g ∈ logOIdeal gau O e r) ∧
      ∀ (y : Ideal O) [y.IsPrime], (∃ j, e j ∈ y) →
        (logIoValue (logOMu (Localization.AtPrime y) (logSub e y))
            (logOVal gau (Localization.AtPrime y) (logSub e y)) =
              logIoValue (logOMu O e) (logOVal gau O e) ↔
          logOCentre gau O e ≤ y) ∧
        (logOCentre gau O e ≤ y →
          (∀ r : ℝ, 0 < r → r ≤ 1 → logOIdeal gau (Localization.AtPrime y) (logSub e y) r =
            (logOIdeal gau O e r).map (algebraMap O (Localization.AtPrime y))) ∧
          logOCentre gau (Localization.AtPrime y) (logSub e y) =
            (logOCentre gau O e).map (algebraMap O (Localization.AtPrime y)) ∧
          ∀ j : {j // e j ∈ y}, logOWeights gau (Localization.AtPrime y) (logSub e y) j =
            logOWeights gau O e j.1)

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 400000 in

theorem logVertexO_main {d p₀ : ℕ} (gau : Gauge (d + 2)) (hg : ∀ p, p₀ ≤ p → gau.Good p)
    (hmap : LogOMapRingEquivProp.{u} gau p₀) (hre : LogOReindexProp.{u} gau p₀)
    (hineq : LogOIneqProp.{u} gau p₀) (hdelta : LogVertexODeltaProp.{u} gau p₀) :
    ∀ (O : Type u) [CommRing O] [IsLocalRing O] {ι : Type} [Fintype ι] (e : ι → O),
    LogLocal p₀ d O e → ringKrullDim O ≤ (d : WithBot ℕ∞) → 1 < logOMu O e →
    logOWeights gau O e ≠ 0 →
    ∀ (m a f : ℕ) (x : Fin m → O) (Y : Fin a → O) (u : Fin f → O) (N : ℕ) (nY : Fin a → ℕ)
      (nE : ι → ℕ), 0 < N → (∀ j, logOWeights gau O e j = (nE j : ℚ) / N) →
      IsLogLift (logOIdeal gau O e) (logOCentre gau O e) e (logOWeights gau O e) x Y u
        (fun j => (nY j : ℚ) / N) →
      IsIndependentModulo e x Y u →
      ∀ (q₁ : Ideal (logVertexAlgebra x Y e N nY nE)) [q₁.IsPrime], IsHomogeneousIdealOf q₁ →
        logVertexT x Y e N nY nE ∈ q₁ →
        (maximalIdeal O).map (algebraMap O (logVertexAlgebra x Y e N nY nE)) ≤ q₁ →
        ¬ ((∀ i, logVertexX x Y e N nY nE i ∈ q₁) ∧ (∀ j, logVertexY x Y e N nY nE j ∈ q₁) ∧
            ∀ j, 0 < logOWeights gau O e j → logVertexE x Y e N nY nE j ∈ q₁) →
          LogLocal p₀ d (Localization.AtPrime q₁) (logVertexFamily x Y e N nY nE q₁) ∧
            logIoValue (logOMu O e) (logOVal gau O e) <
              logIoValue (logOMu (Localization.AtPrime q₁) (logVertexFamily x Y e N nY nE q₁))
                (logOVal gau (Localization.AtPrime q₁) (logVertexFamily x Y e N nY nE q₁)) := by
  intro O _ _ ι _ e hO hdim hmu hw0 m a f x Y u N nY nE hN hεw hLift _ q₁ _ hq₁ hT _ hnot
  classical
  have hNO : IsNoetherianRing O := hO.excellent.1
  have := hO.isDomain

  let e₀ : Fin (Fintype.card ι) → O := fun k => e ((Fintype.equivFin ι).symm k)
  let nE₀ : Fin (Fintype.card ι) → ℕ := fun k => nE ((Fintype.equivFin ι).symm k)
  have hO₀ : LogLocal p₀ d O e₀ := logVertexO_logLocal_reindex e (Fintype.equivFin ι).symm hO
  obtain ⟨hGL, hε⟩ := logLift_of_isLogLift gau hg e hO hmu hw0 x Y u _ hLift
  have hx : ∀ i, x i ∈ maximalIdeal O := fun i =>
    hLift.2.1 ▸ Ideal.subset_span (Or.inl (Or.inl (Or.inl ⟨i, rfl⟩)))
  have hY : ∀ j, Y j ∈ maximalIdeal O := fun j =>
    hLift.2.1 ▸ Ideal.subset_span (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩)))
  have he₀ : ∀ k, e₀ k ∈ maximalIdeal O := fun k => hO.mem_maximalIdeal _
  have hw0' : logEpStar (logCompletion O) (logOFamily O e) gau gau ≠ 0 := by
    intro h
    apply hw0
    funext j
    rw [logOWeights_eq_logEpStar, h]
    rfl
  have hεN : ∀ k, logEpStar (logCompletion O) (logOFamily O e) gau gau k = (nE₀ k : ℚ) / N := by
    intro k
    have := hεw ((Fintype.equivFin ι).symm k)
    rwa [logOWeights_eq_logEpStar, Equiv.apply_symm_apply] at this
  have hnE : ∀ j, 0 < logOWeights gau O e j → 0 < nE j := by
    intro j hj
    rw [hεw j] at hj
    rcases Nat.eq_zero_or_pos (nE j) with h | h
    · simp [h] at hj
    · exact h
  have hpos : ∃ k, 0 < nE₀ k := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hw0
    refine ⟨Fintype.equivFin ι j, ?_⟩
    simp only [nE₀, Equiv.symm_apply_apply]
    rw [hεw j] at hj
    rcases Nat.eq_zero_or_pos (nE j) with h | h
    · simp [h] at hj
    · exact h
  have : (logVertexIdeal x Y e₀ N nY nE₀).IsPrime :=
    (logVertexIdeal_isMaximal x Y e₀ N nY nE₀ hx hY he₀).isPrime
  have := logVertexO_finiteType x Y e₀ N nY nE₀
  have : IsNoetherianRing (logVertexAlgebra x Y e₀ N nY nE₀) :=
    Algebra.FiniteType.isNoetherianRing O _
  have : IsNoetherianRing (Localization.AtPrime (logVertexIdeal x Y e₀ N nY nE₀)) :=
    IsLocalization.isNoetherianRing (logVertexIdeal x Y e₀ N nY nE₀).primeCompl _ inferInstance
  obtain ⟨hG, hGmu, hGval, hGep, hGP⟩ := logDrop e₀ hO₀ hdim gau hg x Y u
    (fun j => (nY j : ℚ) / N) hGL hε (Or.inl hw0') N nY nE₀ hN (fun j => rfl) hεN
  have hε₀ : (fun j => algebraMap O (logCompletion O) (e₀ j)) = logOFamily O e := rfl
  rw [hε₀] at hGmu hGval hGep
  have hgood : gau.Good (ringChar (ResidueField (logCompletion
      (Localization.AtPrime (logVertexIdeal x Y e₀ N nY nE₀))))) := hg _ hG.le_residueChar
  have hO' := logVertexO_logLocal x Y e₀ N nY nE₀ hO₀ hpos hG
  have hfam := logVertexO_logOFamily x Y e₀ N nY nE₀
  have hmu' : logOMu (Localization.AtPrime (logVertexIdeal x Y e₀ N nY nE₀))
      (logVertexO_family x Y e₀ N nY nE₀) = logOMu O e := by
    rw [logOMu_eq_logMu, hfam, logTransport_mu_comp, hGmu, logOMu_eq_logMu]
  have hval' : logOVal gau (Localization.AtPrime (logVertexIdeal x Y e₀ N nY nE₀))
      (logVertexO_family x Y e₀ N nY nE₀) = logOVal gau O e := by
    rw [logOVal_eq_logVal, hfam, logTransport_val_comp, hGval, logOVal_eq_logVal]

  let τ : Option ι ≃ Fin (Fintype.card ι + 1) :=
    (Equiv.optionCongr (Fintype.equivFin ι)).trans (finSuccEquiv (Fintype.card ι)).symm
  let F : Option ι → Localization.AtPrime (logVertexIdeal x Y e₀ N nY nE₀) :=
    logVertexO_family x Y e₀ N nY nE₀ ∘ τ
  have hFnone : F none = algebraMap (logVertexAlgebra x Y e₀ N nY nE₀)
      (Localization.AtPrime (logVertexIdeal x Y e₀ N nY nE₀)) (logVertexT x Y e₀ N nY nE₀) := by
    simp [F, τ, logVertexO_family, logVertexO_gens]
  have hFsome : ∀ j, F (some j) = algebraMap (logVertexAlgebra x Y e₀ N nY nE₀)
      (Localization.AtPrime (logVertexIdeal x Y e₀ N nY nE₀))
        (logVertexE x Y e₀ N nY nE₀ (Fintype.equivFin ι j)) := by
    intro j
    simp [F, τ, logVertexO_family, logVertexO_gens]
  have hOF : LogLocal p₀ d _ F := logVertexO_logLocal_reindex _ τ hO'
  have hreF := hre _ (logVertexO_family x Y e₀ N nY nE₀) τ hO'
  have hmuF : 1 < logOMu _ F := by
    rw [hreF.1, hmu']
    exact hmu
  have hwF : logOWeights gau _ F ≠ 0 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hw0
    intro h
    apply hj
    have h1 := congrFun h (some j)
    rw [hreF.2.2.2.2] at h1
    simp only [Function.comp_apply, Pi.zero_apply] at h1 ⊢
    rw [logOWeights_eq_logEpStar, hfam, logTransport_epStar_comp _ _ gau hgood hG] at h1
    simp only [Function.comp_apply, Equiv.symm_apply_apply] at h1
    rw [hGep] at h1
    rw [logOWeights_eq_logEpStar]
    simpa [τ] using h1

  have hAA : logVertexAlgebra x Y e₀ N nY nE₀ = logVertexAlgebra x Y e N nY nE := by
    unfold logVertexAlgebra
    congr 2
    exact (Fintype.equivFin ι).symm.surjective.range_comp
      (fun j => Laurent.monomial (fun _ => -(nE j : ℤ)) (e j))
  let Ψ := Subalgebra.equivOfEq _ _ hAA
  have hΨT : Ψ (logVertexT x Y e₀ N nY nE₀) = logVertexT x Y e N nY nE := Subtype.ext rfl
  have hΨX : ∀ i, Ψ (logVertexX x Y e₀ N nY nE₀ i) = logVertexX x Y e N nY nE i :=
    fun i => Subtype.ext rfl
  have hΨY : ∀ j, Ψ (logVertexY x Y e₀ N nY nE₀ j) = logVertexY x Y e N nY nE j :=
    fun j => Subtype.ext rfl
  have hΨE : ∀ j, Ψ (logVertexE x Y e₀ N nY nE₀ (Fintype.equivFin ι j)) =
      logVertexE x Y e N nY nE j := by
    intro j
    apply Subtype.ext
    show Laurent.monomial (fun _ => -(nE₀ (Fintype.equivFin ι j) : ℤ)) (e₀ (Fintype.equivFin ι j)) =
      Laurent.monomial (fun _ => -(nE j : ℤ)) (e j)
    simp [nE₀, e₀]

  let q₀ : Ideal (logVertexAlgebra x Y e₀ N nY nE₀) := q₁.comap Ψ
  have : q₀.IsPrime := Ideal.comap_isPrime _ _
  have hq₀ : ∀ z ∈ q₀, algebraMap O _ ((z : Laurent O 1).coeff 0) ∈ q₀ := by
    intro z hz
    rw [Ideal.mem_comap] at hz ⊢
    rw [AlgEquiv.commutes]
    have hc : Laurent.component ((Ψ z : logVertexAlgebra x Y e N nY nE) : Laurent O 1) 0 =
        algebraMap O (Laurent O 1) ((z : Laurent O 1).coeff 0) := by
      rw [AddMonoidAlgebra.coe_algebraMap]
      rfl
    have hmemc : Laurent.component ((Ψ z : logVertexAlgebra x Y e N nY nE) : Laurent O 1) 0 ∈
        logVertexAlgebra x Y e N nY nE := hc ▸ Subalgebra.algebraMap_mem _ _
    convert hq₁ (Ψ z) hz 0 hmemc using 1
    exact Subtype.ext hc.symm
  have hq₀le : q₀ ≤ logVertexIdeal x Y e₀ N nY nE₀ :=
    logVertexO_le_vertexIdeal x Y e₀ N nY nE₀ hx hY he₀ q₀ hq₀
  have hdisj : Disjoint ((logVertexIdeal x Y e₀ N nY nE₀).primeCompl :
      Set (logVertexAlgebra x Y e₀ N nY nE₀)) (q₀ : Set (logVertexAlgebra x Y e₀ N nY nE₀)) := by
    rw [Set.disjoint_left]
    intro z hz hzq
    exact hz (hq₀le hzq)
  let y : Ideal (Localization.AtPrime (logVertexIdeal x Y e₀ N nY nE₀)) :=
    q₀.map (algebraMap _ _)
  have : y.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint _ _ q₀ inferInstance hdisj
  have hcomap : y.comap (algebraMap _ _) = q₀ :=
    IsLocalization.under_map_of_isPrime_disjoint _ _ inferInstance hdisj
  have hmy : ∀ z, algebraMap (logVertexAlgebra x Y e₀ N nY nE₀)
      (Localization.AtPrime (logVertexIdeal x Y e₀ N nY nE₀)) z ∈ y ↔ Ψ z ∈ q₁ := by
    intro z
    rw [← Ideal.mem_comap, hcomap, Ideal.mem_comap]
  have hmemT : F none ∈ y := by
    rw [hFnone, hmy, hΨT]
    exact hT
  have hmemF : ∀ j, F (some j) ∈ y ↔ logVertexE x Y e N nY nE j ∈ q₁ := by
    intro j
    rw [hFsome, hmy, hΨE]

  obtain ⟨hLy, hle⟩ := hineq _ F hOF y ⟨none, hmemT⟩
  have hδ := ((hdelta _ F hOF hmuF hwF).2.2.2 y ⟨none, hmemT⟩).1
  have hne : ¬ logOCentre gau _ F ≤ y := by
    intro hc
    apply hnot
    rw [hreF.2.2.2.1, logOCentre_eq_comap, hfam, logTransport_pStar_comp _ _ gau hgood hG, hGP] at hc
    have hS : ∀ z ∈ (Set.range (logVertexX x Y e₀ N nY nE₀) ∪
        Set.range (logVertexY x Y e₀ N nY nE₀) ∪
        {z | ∃ j, 0 < nE₀ j ∧ z = logVertexE x Y e₀ N nY nE₀ j}), Ψ z ∈ q₁ := by
      intro z hz
      rw [← hmy]
      apply hc
      rw [Ideal.mem_comap]
      exact Ideal.subset_span ⟨z, hz, rfl⟩
    refine ⟨fun i => ?_, fun j => ?_, fun j hj => ?_⟩
    · rw [← hΨX i]
      exact hS _ (Or.inl (Or.inl ⟨i, rfl⟩))
    · rw [← hΨY j]
      exact hS _ (Or.inl (Or.inr ⟨j, rfl⟩))
    · rw [← hΨE j]
      refine hS _ (Or.inr ⟨Fintype.equivFin ι j, ?_, rfl⟩)
      simp only [nE₀, Equiv.symm_apply_apply]
      exact hnE j hj
  have hlt := lt_of_le_of_ne hle (fun h => hne (hδ.mp h.symm))
  rw [hreF.1, hreF.2.1, hmu', hval'] at hlt

  have hpc : (y.comap (algebraMap (logVertexAlgebra x Y e₀ N nY nE₀)
      (Localization.AtPrime (logVertexIdeal x Y e₀ N nY nE₀)))).primeCompl = q₀.primeCompl := by
    ext z
    rw [Ideal.mem_primeCompl_iff, Ideal.mem_primeCompl_iff, hcomap]
  have hloc : IsLocalization q₀.primeCompl (Localization.AtPrime y) := by
    have h0 : IsLocalization (y.comap (algebraMap (logVertexAlgebra x Y e₀ N nY nE₀)
        (Localization.AtPrime (logVertexIdeal x Y e₀ N nY nE₀)))).primeCompl
        (Localization.AtPrime y) :=
      IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
        (logVertexIdeal x Y e₀ N nY nE₀).primeCompl
        (S := Localization.AtPrime (logVertexIdeal x Y e₀ N nY nE₀)) (Localization.AtPrime y) y
    rw [hpc] at h0
    exact h0
  let Φ₁ : Localization.AtPrime q₀ ≃ₐ[logVertexAlgebra x Y e₀ N nY nE₀] Localization.AtPrime y :=
    IsLocalization.algEquiv q₀.primeCompl _ _
  have hsub : q₀.primeCompl.map Ψ.toRingEquiv.toMonoidHom = q₁.primeCompl := by
    ext z
    simp only [Submonoid.mem_map, Ideal.mem_primeCompl_iff]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact hw
    · intro hz
      refine ⟨Ψ.symm z, ?_, ?_⟩
      · show Ψ (Ψ.symm z) ∉ q₁
        rwa [AlgEquiv.apply_symm_apply]
      · show Ψ (Ψ.symm z) = z
        exact AlgEquiv.apply_symm_apply _ _
  let Φ₂ : Localization.AtPrime q₀ ≃+* Localization.AtPrime q₁ :=
    IsLocalization.ringEquivOfRingEquiv _ _ Ψ.toRingEquiv hsub
  let Φ : Localization.AtPrime y ≃+* Localization.AtPrime q₁ := Φ₁.symm.toRingEquiv.trans Φ₂
  have hΦ : ∀ z, Φ (algebraMap _ (Localization.AtPrime y) (algebraMap _
      (Localization.AtPrime (logVertexIdeal x Y e₀ N nY nE₀)) z)) =
        algebraMap _ (Localization.AtPrime q₁) (Ψ z) := by
    intro z
    rw [← IsScalarTower.algebraMap_apply]
    show Φ₂ (Φ₁.symm (algebraMap _ _ z)) = _
    rw [AlgEquiv.commutes]
    exact IsLocalization.ringEquivOfRingEquiv_eq _ _
  let σ : Option {j // logVertexE x Y e N nY nE j ∈ q₁} ≃ {o : Option ι // F o ∈ y} :=
    { toFun := fun o => match o with
        | none => ⟨none, hmemT⟩
        | some j => ⟨some j.1, (hmemF j.1).mpr j.2⟩
      invFun := fun o => match o with
        | ⟨none, _⟩ => none
        | ⟨some j, h⟩ => some ⟨j, (hmemF j).mp h⟩
      left_inv := by rintro (_ | ⟨j, hj⟩) <;> rfl
      right_inv := by rintro ⟨_ | j, h⟩ <;> rfl }
  have hfamq : (fun i => Φ ((logSub F y ∘ σ) i)) = logVertexFamily x Y e N nY nE q₁ := by
    funext i
    rcases i with _ | ⟨j, hj⟩
    · show Φ (algebraMap _ _ (F none)) = algebraMap _ _ (logVertexT x Y e N nY nE)
      rw [hFnone, hΦ, hΨT]
    · show Φ (algebraMap _ _ (F (some j))) = algebraMap _ _ (logVertexE x Y e N nY nE j)
      rw [hFsome, hΦ, hΨE]
  have hLσ := logVertexO_logLocal_reindex (logSub F y) σ hLy
  have hLΦ := logVertexO_logLocal_ringEquiv _ Φ hLσ
  have h1 := hre _ (logSub F y) σ hLy
  have h2 := hmap _ _ (logSub F y ∘ σ) Φ hLσ
  rw [hfamq] at hLΦ h2
  refine ⟨hLΦ, ?_⟩
  rw [h2.1, h2.2.1, h1.1, h1.2.1]
  exact hlt

end LargeCharacteristic.Mixed

end
