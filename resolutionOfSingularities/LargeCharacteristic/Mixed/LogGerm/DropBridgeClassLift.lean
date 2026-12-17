import Desingularization.MathlibCompat.RingHom
import LargeCharacteristic.Mixed.LogGerm.DropBridgeCone

noncomputable section

universe u

open scoped ENNReal Classical

open IsLocalRing

namespace LargeCharacteristic.Mixed

section DropBridgeClassLift

variable {D : Type u} [CommRing D] {s m a : ℕ} {x : Fin m → D} {Y : Fin a → D}
  {e : Fin s → D} {N : ℕ} {nY : Fin a → ℕ} {nE : Fin s → ℕ}

private theorem logDropClassLift_const_eq (k : ℕ) (c : D) (b : logVertexAlgebra x Y e N nY nE)
    (hb : (b : Laurent D 1) = Laurent.monomial (fun _ => -(k : ℤ)) c) :
    algebraMap D (logVertexAlgebra x Y e N nY nE) c = logVertexT x Y e N nY nE ^ k * b := by
  apply Subtype.ext
  rw [Subalgebra.coe_algebraMap, Subalgebra.coe_mul, Subalgebra.coe_pow, hb]
  show algebraMap D (Laurent D 1) c = Laurent.tau 0 ^ k * Laurent.monomial _ c
  rw [Laurent.tau, Laurent.monomial, Laurent.monomial, AddMonoidAlgebra.single_pow,
    AddMonoidAlgebra.single_mul_single, one_pow, one_mul, AddMonoidAlgebra.coe_algebraMap,
    Function.comp_apply]
  congr 1
  funext i
  fin_cases i
  simp

private theorem logDropClassLift_base_mk (d : D) :
    algebraMap (logConeBase x Y e N nY nE) (logGrRed x Y e N nY nE) (Ideal.Quotient.mk _ d) =
      logGrRedMk x Y e N nY nE
        (Ideal.Quotient.mk _ (algebraMap D (logVertexAlgebra x Y e N nY nE) d)) := by
  show logGrRedMk x Y e N nY nE
    (RingHom.kerLift (algebraMap D (logGr x Y e N nY nE)) (Ideal.Quotient.mk _ d)) = _
  rw [RingHom.kerLift_mk, Ideal.Quotient.mk_algebraMap]

private theorem logDropClassLift_X_mem (i : Fin m) :
    logGrRedMk x Y e N nY nE (logConeX x Y e N nY nE i) ∈ logGrRedGrading x Y e N nY nE N :=
  Submodule.subset_span ⟨x i, logVertexX x Y e N nY nE i, rfl, rfl⟩

private theorem logDropClassLift_Y_mem (j : Fin a) :
    logGrRedMk x Y e N nY nE (Ideal.Quotient.mk _ (logVertexY x Y e N nY nE j)) ∈
      logGrRedGrading x Y e N nY nE (nY j) :=
  Submodule.subset_span ⟨Y j, logVertexY x Y e N nY nE j, rfl, rfl⟩

private theorem logDropClassLift_E_mem (j : Fin s) :
    logGrRedE x Y e N nY nE j ∈ logGrRedGrading x Y e N nY nE (nE j) :=
  Submodule.subset_span ⟨e j, logVertexE x Y e N nY nE j, rfl, rfl⟩

private theorem logDropClassLift_irr {k : ℕ} (hk : k ≠ 0) {z : logGrRed x Y e N nY nE}
    (hz : z ∈ logGrRedGrading x Y e N nY nE k) :
    z ∈ (HomogeneousIdeal.irrelevant (logGrRedGrading x Y e N nY nE)).toIdeal :=
  (coneCompletion_mem_irrelevant_iff (𝒜 := logGrRedGrading x Y e N nY nE) z).2
    (DirectSum.decompose_of_mem_ne _ hz hk)

private def logDropClassLiftKH (x : Fin m → D) (Y : Fin a → D) (e : Fin s → D) (N : ℕ)
    (nY : Fin a → ℕ) (nE : Fin s → ℕ) : Ideal (logGrRed x Y e N nY nE) :=
  Ideal.span (Set.range (fun i => logGrRedMk x Y e N nY nE (logConeX x Y e N nY nE i)) ∪
    Set.range (fun j => logGrRedMk x Y e N nY nE (Ideal.Quotient.mk _ (logVertexY x Y e N nY nE j))) ∪
    {z | ∃ j, 0 < nE j ∧ z = logGrRedE x Y e N nY nE j})

variable [IsLocalRing D] {p₀ N₀ f : ℕ} {u : Fin f → D}

private theorem logDropClassLift_sub_mem_KH (hS : IsLogConeData (e := e) p₀ N₀ x Y u N nY nE)
    (h : logGrRed x Y e N nY nE) :
    ∃ c : logConeBase x Y e N nY nE,
      h - algebraMap (logConeBase x Y e N nY nE) (logGrRed x Y e N nY nE) c ∈
        logDropClassLiftKH x Y e N nY nE := by
  obtain ⟨P, rfl⟩ := (logGrRed_isConeCompletionData hS).2 h
  refine ⟨MvPolynomial.constantCoeff (MvPolynomial.constantCoeff P), ?_⟩
  rw [← Ideal.Quotient.eq]
  set π := Ideal.Quotient.mk (logDropClassLiftKH x Y e N nY nE) with hπ
  have hgen : ∀ v, π (logGrRedConeMap x Y e N nY nE (MvPolynomial.X v)) = 0 := by
    intro v
    rw [hπ, Ideal.Quotient.eq_zero_iff_mem, logGrRedConeMap, MvPolynomial.aeval_X]
    rcases v with j | j
    · exact Ideal.subset_span (Or.inl (Or.inr ⟨j, rfl⟩))
    · exact Ideal.subset_span (Or.inr ⟨j.1, j.2, rfl⟩)
  have h1 : π.comp (logGrRedConeMap x Y e N nY nE).toRingHom =
      (π.comp (algebraMap (logConeBase x Y e N nY nE) (logGrRed x Y e N nY nE))).comp
        MvPolynomial.constantCoeff := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun v => ?_)
    · simp only [RingHom.comp_apply, MvPolynomial.constantCoeff_C, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe]
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    · simp only [RingHom.comp_apply, MvPolynomial.constantCoeff_X, map_zero,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      exact hgen v
  have h2 : π.comp (MvPolynomial.eval₂Hom (logGrRedConeMap x Y e N nY nE).toRingHom
      fun i => logGrRedMk x Y e N nY nE (logConeX x Y e N nY nE i)) =
      ((π.comp (algebraMap (logConeBase x Y e N nY nE) (logGrRed x Y e N nY nE))).comp
        MvPolynomial.constantCoeff).comp MvPolynomial.constantCoeff := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_C, MvPolynomial.constantCoeff_C]
      exact RingHom.congr_fun h1 r
    · simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', MvPolynomial.constantCoeff_X,
        map_zero]
      rw [hπ, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (Or.inl (Or.inl ⟨i, rfl⟩))
  exact RingHom.congr_fun h2 P

private theorem logDropClassLift_irr_le (hS : IsLogConeData (e := e) p₀ N₀ x Y u N nY nE) :
    (HomogeneousIdeal.irrelevant (logGrRedGrading x Y e N nY nE)).toIdeal ≤
      logDropClassLiftKH x Y e N nY nE := by
  intro h hh
  obtain ⟨c, hc⟩ := logDropClassLift_sub_mem_KH hS h
  have hle : logDropClassLiftKH x Y e N nY nE ≤
      (HomogeneousIdeal.irrelevant (logGrRedGrading x Y e N nY nE)).toIdeal := by
    rw [logDropClassLiftKH, Ideal.span_le]
    rintro _ ((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨j, hj, rfl⟩)
    · exact logDropClassLift_irr hS.N_pos.ne' (logDropClassLift_X_mem i)
    · exact logDropClassLift_irr (hS.nY_pos j).ne' (logDropClassLift_Y_mem j)
    · exact logDropClassLift_irr hj.ne' (logDropClassLift_E_mem j)
  have hcirr : algebraMap (logConeBase x Y e N nY nE) (logGrRed x Y e N nY nE) c ∈
      (HomogeneousIdeal.irrelevant (logGrRedGrading x Y e N nY nE)).toIdeal := by
    have := Ideal.sub_mem _ hh (hle hc)
    rwa [sub_sub_cancel] at this
  have hc0 : algebraMap (logConeBase x Y e N nY nE) (logGrRed x Y e N nY nE) c = 0 := by
    rw [coneCompletion_mem_irrelevant_iff, DirectSum.decompose_of_mem_same _
      (SetLike.algebraMap_mem_graded (logGrRedGrading x Y e N nY nE) c)] at hcirr
    exact hcirr
  rw [hc0, sub_zero] at hc
  exact hc

private theorem logDropClassLift_mem_max (hS : IsLogConeData (e := e) p₀ N₀ x Y u N nY nE)
    [IsLocalRing (logDropCone x Y e N nY nE)]
    {h : logGrRed x Y e N nY nE} {c : logConeBase x Y e N nY nE} (hc : ¬ IsUnit c)
    (hh : h - algebraMap (logConeBase x Y e N nY nE) (logGrRed x Y e N nY nE) c ∈
      (HomogeneousIdeal.irrelevant (logGrRedGrading x Y e N nY nE)).toIdeal) :
    logDropConeMk x Y e N nY nE h ∈ maximalIdeal (logDropCone x Y e N nY nE) := by
  have := hS.germ.isNoetherianRing
  have h𝒜 := (logGrRed_isConeCompletionData hS).1
  have := coneCompletion_isNoetherianRing_of_data h𝒜
  have h0 : coneComponent (logGrRedGrading x Y e N nY nE) 0
      (algebraMap (logGrRed x Y e N nY nE) (logDropCone x Y e N nY nE) h) =
      algebraMap (logConeBase x Y e N nY nE) (logGrRed x Y e N nY nE) c := by
    rw [coneComponent_algebraMap]
    have h1 := (coneCompletion_mem_irrelevant_iff _).1 hh
    rw [coneCompletion_decompose_sub, DirectSum.decompose_of_mem_same _
      (SetLike.algebraMap_mem_graded (logGrRedGrading x Y e N nY nE) c), sub_eq_zero] at h1
    exact h1
  show algebraMap (logGrRed x Y e N nY nE) (logDropCone x Y e N nY nE) h ∈ _
  rw [mem_maximalIdeal, mem_nonunits_iff, coneCompletion_isUnit_iff h𝒜.zero_eq h𝒜.injective h0]
  exact hc

private theorem logDropClassLift_not_isUnit_mk (hS : IsLogConeData (e := e) p₀ N₀ x Y u N nY nE)
    {d : D} (hd : d ∈ maximalIdeal D) :
    ¬ IsUnit (Ideal.Quotient.mk (RingHom.ker (algebraMap D (logGr x Y e N nY nE))) d) := by
  rintro ⟨v, hv⟩
  obtain ⟨d', hd'⟩ := Ideal.Quotient.mk_surjective (↑v⁻¹ : logConeBase x Y e N nY nE)
  have hP : (RingHom.ker (algebraMap D (logGr x Y e N nY nE))).IsPrime := (logConeBase_equiv hS).1
  have hone : Ideal.Quotient.mk (RingHom.ker (algebraMap D (logGr x Y e N nY nE))) (d * d') = 1 := by
    rw [map_mul, hd', ← hv, Units.mul_inv]
  have hmem : d * d' - 1 ∈ maximalIdeal D :=
    IsLocalRing.le_maximalIdeal hP.ne_top (Ideal.Quotient.eq.1 (by rw [hone, map_one]))
  have h1 : (1 : D) ∈ maximalIdeal D := by
    have := Ideal.sub_mem _ (Ideal.mul_mem_right d' _ hd) hmem
    rwa [sub_sub_cancel] at this
  exact (maximalIdeal.isMaximal D).ne_top ((Ideal.eq_top_iff_one _).2 h1)

private theorem logDropClassLift_nontrivial (hS : IsLogConeData (e := e) p₀ N₀ x Y u N nY nE) :
    Nontrivial (logConeBase x Y e N nY nE) :=
  Ideal.Quotient.nontrivial_iff.mpr (logConeBase_equiv hS).1.ne_top

private def logDropClassLiftGens (x : Fin m → D) (Y : Fin a → D) (e : Fin s → D) (N : ℕ)
    (nY : Fin a → ℕ) (nE : Fin s → ℕ) (u : Fin f → D) : Set (logDropCone x Y e N nY nE) :=
  Set.range (fun i => logDropConeMk x Y e N nY nE
      (logGrRedMk x Y e N nY nE (logConeX x Y e N nY nE i))) ∪
    Set.range (fun j => logDropConeMk x Y e N nY nE
      (logGrRedMk x Y e N nY nE (Ideal.Quotient.mk _ (logVertexY x Y e N nY nE j)))) ∪
    Set.range (fun k => logDropConeMk x Y e N nY nE
      (algebraMap (logConeBase x Y e N nY nE) (logGrRed x Y e N nY nE)
        (Ideal.Quotient.mk _ (u k)))) ∪
    Set.range (logDropConeE x Y e N nY nE)

private theorem logDropClassLift_image_eq (k : ℕ) (c : D) (b : logVertexAlgebra x Y e N nY nE)
    (hb : (b : Laurent D 1) = Laurent.monomial (fun _ => -(k : ℤ)) c) :
    logDropConeMk x Y e N nY nE (algebraMap (logConeBase x Y e N nY nE) (logGrRed x Y e N nY nE)
      (Ideal.Quotient.mk _ c)) =
      logDropConeMk x Y e N nY nE (logGrRedMk x Y e N nY nE
        (Ideal.Quotient.mk _ (logVertexT x Y e N nY nE))) ^ k *
      logDropConeMk x Y e N nY nE (logGrRedMk x Y e N nY nE (Ideal.Quotient.mk _ b)) := by
  rw [logDropClassLift_base_mk, logDropClassLift_const_eq k c b hb, map_mul, map_mul, map_mul,
    map_pow, map_pow, map_pow]

private theorem logDropClassLift_base_mem (hS : IsLogConeData (e := e) p₀ N₀ x Y u N nY nE)
    {d : D} (hd : d ∈ maximalIdeal D) :
    logDropConeMk x Y e N nY nE (algebraMap (logConeBase x Y e N nY nE) (logGrRed x Y e N nY nE)
      (Ideal.Quotient.mk _ d)) ∈ Ideal.span (logDropClassLiftGens x Y e N nY nE u) := by
  rw [← hS.preLift.1] at hd
  induction hd using Submodule.span_induction with
  | mem y hy =>
    rcases hy with ((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨k, rfl⟩) | ⟨j, rfl⟩
    · rw [logDropClassLift_image_eq N (x i) (logVertexX x Y e N nY nE i) rfl]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inl (Or.inl (Or.inl ⟨i, rfl⟩))))
    · rw [logDropClassLift_image_eq (nY j) (Y j) (logVertexY x Y e N nY nE j) rfl]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩))))
    · exact Ideal.subset_span (Or.inl (Or.inr ⟨k, rfl⟩))
    · rw [logDropClassLift_image_eq (nE j) (e j) (logVertexE x Y e N nY nE j) rfl]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inr ⟨j, rfl⟩))
  | zero =>
    rw [map_zero, map_zero, map_zero]
    exact zero_mem _
  | add y z _ _ hy hz =>
    rw [map_add, map_add, map_add]
    exact add_mem hy hz
  | smul r y _ hy =>
    rw [smul_eq_mul, map_mul, map_mul, map_mul]
    exact Ideal.mul_mem_left _ _ hy

private theorem logDropClassLift_KH_le :
    (logDropClassLiftKH x Y e N nY nE).map
        (algebraMap (logGrRed x Y e N nY nE) (logDropCone x Y e N nY nE)) ≤
      Ideal.span (logDropClassLiftGens x Y e N nY nE u) := by
  rw [logDropClassLiftKH, Ideal.map_span, Ideal.span_le]
  rintro _ ⟨_, ((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨j, -, rfl⟩), rfl⟩
  · exact Ideal.subset_span (Or.inl (Or.inl (Or.inl ⟨i, rfl⟩)))
  · exact Ideal.subset_span (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩)))
  · exact Ideal.subset_span (Or.inr ⟨j, rfl⟩)

private theorem logDropClassLift_gens_le (hS : IsLogConeData (e := e) p₀ N₀ x Y u N nY nE)
    [IsLocalRing (logDropCone x Y e N nY nE)]
    (hE : ∀ j, logDropConeE x Y e N nY nE j ∈ maximalIdeal (logDropCone x Y e N nY nE)) :
    Ideal.span (logDropClassLiftGens x Y e N nY nE u) ≤ maximalIdeal (logDropCone x Y e N nY nE) := by
  have := logDropClassLift_nontrivial hS
  rw [Ideal.span_le]
  rintro _ (((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨k, rfl⟩) | ⟨j, rfl⟩)
  · refine logDropClassLift_mem_max hS (c := 0) not_isUnit_zero ?_
    rw [map_zero, sub_zero]
    exact logDropClassLift_irr hS.N_pos.ne' (logDropClassLift_X_mem i)
  · refine logDropClassLift_mem_max hS (c := 0) not_isUnit_zero ?_
    rw [map_zero, sub_zero]
    exact logDropClassLift_irr (hS.nY_pos j).ne' (logDropClassLift_Y_mem j)
  · have huk : u k ∈ maximalIdeal D := by
      rw [← hS.preLift.1]
      exact Ideal.subset_span (Or.inl (Or.inr ⟨k, rfl⟩))
    refine logDropClassLift_mem_max hS (logDropClassLift_not_isUnit_mk hS huk) ?_
    rw [sub_self]
    exact zero_mem _
  · exact hE j

private theorem logDropClassLift_le_gens (hS : IsLogConeData (e := e) p₀ N₀ x Y u N nY nE)
    [IsLocalRing (logDropCone x Y e N nY nE)] :
    maximalIdeal (logDropCone x Y e N nY nE) ≤ Ideal.span (logDropClassLiftGens x Y e N nY nE u) := by
  have := hS.germ.isNoetherianRing
  have h𝒜 := (logGrRed_isConeCompletionData hS).1
  have := coneCompletion_isNoetherianRing_of_data h𝒜
  intro z hz
  obtain ⟨c, hc⟩ := h𝒜.zero_eq _ (coneComponent_mem 0 z)
  have hsub : coneComponent (logGrRedGrading x Y e N nY nE) 0
      (z - algebraMap (logGrRed x Y e N nY nE) (logDropCone x Y e N nY nE)
        (algebraMap (logConeBase x Y e N nY nE) (logGrRed x Y e N nY nE) c)) = 0 := by
    rw [coneComponent_sub, coneComponent_algebraMap, DirectSum.decompose_of_mem_same _
      (SetLike.algebraMap_mem_graded (logGrRedGrading x Y e N nY nE) c), hc, sub_self]
  have h1 := Ideal.map_mono (logDropClassLift_irr_le hS) (coneCompletion_mem_map_of_zero hsub)
  have hcu : ¬ IsUnit c := fun hu =>
    (mem_nonunits_iff.1 ((mem_maximalIdeal _).1 hz)) (coneCompletion_isUnit_of hu hc.symm)
  obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective c
  have hd : d ∈ maximalIdeal D := (mem_maximalIdeal _).2 fun hu => hcu (hu.map _)
  have h3 := Ideal.add_mem _ (logDropClassLift_KH_le h1) (logDropClassLift_base_mem hS hd)
  rwa [sub_add_cancel] at h3

private def logDropClassLiftIdeal (x : Fin m → D) (Y : Fin a → D) (e : Fin s → D) (N : ℕ)
    (nY : Fin a → ℕ) (nE : Fin s → ℕ) (k : ℕ) : Ideal (logGr x Y e N nY nE) :=
  Ideal.span {z | ∃ β : Fin a → ℕ, k ≤ ∑ j, nY j * β j ∧
      z = ∏ j, Ideal.Quotient.mk (Ideal.span {logVertexT x Y e N nY nE})
        (logVertexY x Y e N nY nE j) ^ β j} ⊔
    Ideal.span (Set.range fun j => Ideal.Quotient.mk (Ideal.span {logVertexT x Y e N nY nE})
      (logVertexE x Y e N nY nE j))

private theorem logDropClassLift_gen_coe (i : Fin (a + s)) :
    ((Fin.append (logVertexY x Y e N nY nE) (logVertexE x Y e N nY nE) i :
      logVertexAlgebra x Y e N nY nE) : Laurent D 1) =
      AddMonoidAlgebra.single (fun _ : Fin 1 => -((Fin.append nY nE i : ℕ) : ℤ))
        (Fin.append Y e i) := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Fin.append_left]; rfl
  · simp only [Fin.append_right]; rfl

private theorem logDropClassLift_prod_mem (k : ℕ) (β : Fin (a + s) → ℕ)
    (hβ : k ≤ ∑ i, Fin.append nY nE i * β i) :
    Ideal.Quotient.mk (Ideal.span {logVertexT x Y e N nY nE})
      (∏ i, Fin.append (logVertexY x Y e N nY nE) (logVertexE x Y e N nY nE) i ^ β i) ∈
      logDropClassLiftIdeal x Y e N nY nE k := by
  classical
  rw [map_prod, Fin.prod_univ_add]
  simp only [map_pow, Fin.append_left, Fin.append_right]
  by_cases hE : ∀ j : Fin s, β (Fin.natAdd a j) = 0
  · have h1 : ∏ j : Fin s, Ideal.Quotient.mk (Ideal.span {logVertexT x Y e N nY nE})
        (logVertexE x Y e N nY nE j) ^ β (Fin.natAdd a j) = 1 :=
      Finset.prod_eq_one fun j _ => by rw [hE j, pow_zero]
    rw [h1, mul_one]
    refine Ideal.mem_sup_left (Ideal.subset_span ⟨fun j => β (Fin.castAdd s j), ?_, rfl⟩)
    rw [Fin.sum_univ_add] at hβ
    simp only [Fin.append_left, Fin.append_right, hE, mul_zero, Finset.sum_const_zero,
      add_zero] at hβ
    exact hβ
  · simp only [not_forall] at hE
    obtain ⟨j, hj⟩ := hE
    refine Ideal.mul_mem_left _ _ (Ideal.mem_sup_right ?_)
    have hdvd : Ideal.Quotient.mk (Ideal.span {logVertexT x Y e N nY nE})
        (logVertexE x Y e N nY nE j) ∣ ∏ j : Fin s, Ideal.Quotient.mk
          (Ideal.span {logVertexT x Y e N nY nE}) (logVertexE x Y e N nY nE j) ^ β (Fin.natAdd a j) :=
      (dvd_pow_self _ hj).trans (Finset.dvd_prod_of_mem
        (fun j => Ideal.Quotient.mk (Ideal.span {logVertexT x Y e N nY nE})
          (logVertexE x Y e N nY nE j) ^ β (Fin.natAdd a j)) (Finset.mem_univ j))
    exact Ideal.mem_of_dvd _ hdvd (Ideal.subset_span ⟨j, rfl⟩)

private theorem logDropClassLift_monomial_mem (k : ℕ) (c : D)
    (hc : c ∈ valuativeMonomialIdeal (Fin.append Y e) (Fin.append nY nE) k) :
    ∃ b : logVertexAlgebra x Y e N nY nE,
      (b : Laurent D 1) = AddMonoidAlgebra.single (fun _ : Fin 1 => -(k : ℤ)) c ∧
      Ideal.Quotient.mk (Ideal.span {logVertexT x Y e N nY nE}) b ∈
        logDropClassLiftIdeal x Y e N nY nE k := by
  classical
  induction hc using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨β, hβ, rfl⟩ := hy
    refine ⟨logVertexT x Y e N nY nE ^ (∑ i, Fin.append nY nE i * β i - k) *
      ∏ i, Fin.append (logVertexY x Y e N nY nE) (logVertexE x Y e N nY nE) i ^ β i, ?_, ?_⟩
    · have hprod : ((∏ i, Fin.append (logVertexY x Y e N nY nE) (logVertexE x Y e N nY nE) i ^ β i :
          logVertexAlgebra x Y e N nY nE) : Laurent D 1) =
          ∏ i, (AddMonoidAlgebra.single (fun _ : Fin 1 => -((Fin.append nY nE i : ℕ) : ℤ))
            (Fin.append Y e i)) ^ β i := by
        rw [SubmonoidClass.coe_finsetProd]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [SubmonoidClass.coe_pow, logDropClassLift_gen_coe]
      rw [Subalgebra.coe_mul, Subalgebra.coe_pow, hprod]
      show (AddMonoidAlgebra.single (Pi.single 0 1) 1 : Laurent D 1) ^ _ * _ = _
      simp only [AddMonoidAlgebra.single_pow]
      rw [AddMonoidAlgebra.prod_single, AddMonoidAlgebra.single_mul_single, one_pow, one_mul]
      congr 1
      funext t
      fin_cases t
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
      rw [if_pos (Subsingleton.elim _ _)]
      simp only [nsmul_eq_mul, mul_one, mul_neg, Finset.sum_neg_distrib]
      rw [Nat.cast_sub hβ, Nat.cast_sum]
      simp only [Nat.cast_mul]
      have hcomm : ∑ i, ((Fin.append nY nE i : ℕ) : ℤ) * (β i : ℤ) =
          ∑ i, (β i : ℤ) * ((Fin.append nY nE i : ℕ) : ℤ) :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
      rw [hcomm]
      ring
    · rw [map_mul]
      exact Ideal.mul_mem_left _ _ (logDropClassLift_prod_mem k β hβ)
  | zero =>
    refine ⟨0, ?_, by rw [map_zero]; exact zero_mem _⟩
    rw [ZeroMemClass.coe_zero, AddMonoidAlgebra.single_zero]
  | add y z _ _ hy hz =>
    obtain ⟨b₁, h₁, r₁⟩ := hy
    obtain ⟨b₂, h₂, r₂⟩ := hz
    refine ⟨b₁ + b₂, ?_, by rw [map_add]; exact add_mem r₁ r₂⟩
    rw [Subalgebra.coe_add, h₁, h₂, AddMonoidAlgebra.single_add]
  | smul d y _ hy =>
    obtain ⟨b, h, r⟩ := hy
    refine ⟨algebraMap D _ d * b, ?_, ?_⟩
    · rw [Subalgebra.coe_mul, Subalgebra.coe_algebraMap, h, smul_eq_mul,
        AddMonoidAlgebra.coe_algebraMap, Function.comp_apply, Algebra.algebraMap_self,
        RingHom.id_apply, AddMonoidAlgebra.single_mul_single, zero_add]
    · rw [map_mul]
      exact Ideal.mul_mem_left _ _ r

private theorem logDropClassLift_exp (M l N : ℕ) (hl : l ≤ M) :
    (fun _ : Fin 1 => -((l * N : ℕ) : ℤ)) + (M - l) • (fun _ : Fin 1 => -(N : ℤ)) =
      M • (fun _ : Fin 1 => -(N : ℤ)) := by
  funext t
  show -((l * N : ℕ) : ℤ) + (M - l) • (-(N : ℤ)) = M • (-(N : ℤ))
  rw [nsmul_eq_mul, nsmul_eq_mul]
  push_cast [Nat.cast_sub hl]
  ring

private theorem logDropClassLift_sum_single {ι : Type*} (S : Finset ι) (l : Fin 1 → ℤ)
    (c : ι → D) :
    ∑ i ∈ S, (AddMonoidAlgebra.single l (c i) : Laurent D 1) =
      AddMonoidAlgebra.single l (∑ i ∈ S, c i) :=
  (map_sum (AddMonoidAlgebra.singleAddHom l) c S).symm

private theorem logDropClassLift_append_weights :
    (Fin.append (fun j => (nY j : ℝ)) fun j => (nE j : ℝ)) =
      fun i => ((Fin.append nY nE i : ℕ) : ℝ) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp

private theorem logDropClassLift_equation (hS : IsLogConeData (e := e) p₀ N₀ x Y u N nY nE)
    (i : Fin m) :
    ∃ (M : ℕ) (c : ℕ → logGr x Y e N nY nE), 1 ≤ M ∧
      (∀ l, c l ∈ logDropClassLiftIdeal x Y e N nY nE (l * N)) ∧
      logConeX x Y e N nY nE i ^ M + ∑ l ∈ Finset.Icc 1 M, c l * logConeX x Y e N nY nE i ^ (M - l) =
        0 := by
  have := hS.germ.isNoetherianRing
  have := hS.germ.isReduced
  have h := hS.mem i
  rw [logDropClassLift_append_weights] at h
  obtain ⟨M, c, hM, hc, heq⟩ := (valuativeLevel_iff_equation _ _ N _).1 h
  have hb := fun l => logDropClassLift_monomial_mem (x := x) (N := N) (l * N) (c l) (hc l)
  choose b hb hbI using hb
  refine ⟨M, fun l => Ideal.Quotient.mk _ (b l), hM, hbI, ?_⟩
  have hzero : logVertexX x Y e N nY nE i ^ M +
      ∑ l ∈ Finset.Icc 1 M, b l * logVertexX x Y e N nY nE i ^ (M - l) = 0 := by
    apply Subtype.ext
    rw [Subalgebra.coe_add, Subalgebra.coe_pow, ZeroMemClass.coe_zero,
      AddSubmonoidClass.coe_finsetSum]
    have hX : ((logVertexX x Y e N nY nE i : logVertexAlgebra x Y e N nY nE) : Laurent D 1) =
        AddMonoidAlgebra.single (fun _ : Fin 1 => -(N : ℤ)) (x i) := rfl
    have hterm : ∀ l ∈ Finset.Icc 1 M,
        ((b l * logVertexX x Y e N nY nE i ^ (M - l) : logVertexAlgebra x Y e N nY nE) :
          Laurent D 1) =
          AddMonoidAlgebra.single (M • (fun _ : Fin 1 => -(N : ℤ))) (c l * x i ^ (M - l)) := by
      intro l hl
      rw [Subalgebra.coe_mul, Subalgebra.coe_pow, hb l, hX, AddMonoidAlgebra.single_pow,
        AddMonoidAlgebra.single_mul_single, logDropClassLift_exp M l N (Finset.mem_Icc.1 hl).2]
    rw [Finset.sum_congr rfl hterm, logDropClassLift_sum_single, hX, AddMonoidAlgebra.single_pow,
      ← AddMonoidAlgebra.single_add, heq, AddMonoidAlgebra.single_zero]
  have h2 := congrArg (Ideal.Quotient.mk (Ideal.span {logVertexT x Y e N nY nE})) hzero
  rw [map_zero, map_add, map_sum] at h2
  simpa only [map_mul, map_pow, logConeX] using h2

private theorem logDropClassLift_algebraMap_eq (d : D) :
    algebraMap D (logGrRed x Y e N nY nE) d =
      logGrRedMk x Y e N nY nE
        (Ideal.Quotient.mk _ (algebraMap D (logVertexAlgebra x Y e N nY nE) d)) := by
  show Ideal.Quotient.mk (nilradical (logGr x Y e N nY nE)) (algebraMap D (logGr x Y e N nY nE) d) = _
  rw [← Ideal.Quotient.mk_algebraMap]
  rfl

private theorem logDropClassLift_ideal_map {R : Type*} [CommRing R] (χ : logGr x Y e N nY nE →+* R)
    (hχ : ∀ j, χ (Ideal.Quotient.mk _ (logVertexE x Y e N nY nE j)) = 0) {k : ℕ}
    {z : logGr x Y e N nY nE} (hz : z ∈ logDropClassLiftIdeal x Y e N nY nE k) :
    χ z ∈ valuativeMonomialIdeal (fun j => χ (Ideal.Quotient.mk _ (logVertexY x Y e N nY nE j)))
      nY k := by
  have hle : logDropClassLiftIdeal x Y e N nY nE k ≤
      (valuativeMonomialIdeal (fun j => χ (Ideal.Quotient.mk _ (logVertexY x Y e N nY nE j)))
        nY k).comap χ := by
    refine sup_le ?_ ?_
    · rw [Ideal.span_le]
      rintro _ ⟨β, hβ, rfl⟩
      rw [SetLike.mem_coe, Ideal.mem_comap, map_prod]
      exact Ideal.subset_span ⟨β, hβ, by simp only [map_pow]⟩
    · rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      rw [SetLike.mem_coe, Ideal.mem_comap, hχ j]
      exact zero_mem _
  exact hle hz

private theorem logDropClassLift_level_of (hS : IsLogConeData (e := e) p₀ N₀ x Y u N nY nE)
    {R : Type*} [CommRing R] [IsReduced R] [IsNoetherianRing R] (χ : logGr x Y e N nY nE →+* R)
    (hχ : ∀ j, χ (Ideal.Quotient.mk _ (logVertexE x Y e N nY nE j)) = 0) (i : Fin m) :
    χ (logConeX x Y e N nY nE i) ∈
      valuativeLevel (fun j => χ (Ideal.Quotient.mk _ (logVertexY x Y e N nY nE j)))
        (fun j => (nY j : ℝ)) N := by
  obtain ⟨M, c, hM, hc, heq⟩ := logDropClassLift_equation hS i
  refine (valuativeLevel_iff_equation _ nY N _).2
    ⟨M, fun l => χ (c l), hM, fun l => logDropClassLift_ideal_map χ hχ (hc l), ?_⟩
  have h := congrArg χ heq
  rw [RingHom.map_add, RingHom.map_finsetSum, RingHom.map_zero,
    RingHom.map_pow] at h
  have hs : ∑ l ∈ Finset.Icc 1 M, χ (c l * logConeX x Y e N nY nE i ^ (M - l)) =
      ∑ l ∈ Finset.Icc 1 M, χ (c l) * χ (logConeX x Y e N nY nE i) ^ (M - l) :=
    Finset.sum_congr rfl fun l _ => by rw [RingHom.map_mul, RingHom.map_pow]
  rw [hs] at h
  exact h

private def logDropClassLiftChi (x : Fin m → D) (Y : Fin a → D) (e : Fin s → D) (N : ℕ)
    (nY : Fin a → ℕ) (nE : Fin s → ℕ) :
    logGr x Y e N nY nE →+* logStratum (logDropCone x Y e N nY nE) (logDropConeE x Y e N nY nE) :=
  (logStratumMk (logDropCone x Y e N nY nE) (logDropConeE x Y e N nY nE)).comp
    ((logDropConeMk x Y e N nY nE).comp (logGrRedMk x Y e N nY nE))

private theorem logDropClassLiftChi_apply (z : logGr x Y e N nY nE) :
    logDropClassLiftChi x Y e N nY nE z =
      logStratumMk (logDropCone x Y e N nY nE) (logDropConeE x Y e N nY nE)
        (logDropConeMk x Y e N nY nE (logGrRedMk x Y e N nY nE z)) := rfl

private theorem logDropClassLiftChi_E (j : Fin s) :
    logDropClassLiftChi x Y e N nY nE (Ideal.Quotient.mk _ (logVertexE x Y e N nY nE j)) = 0 := by
  rw [logDropClassLiftChi_apply, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.le_radical (Ideal.subset_span ⟨j, rfl⟩)

private theorem logDropClassLift_level (hS : IsLogConeData (e := e) p₀ N₀ x Y u N nY nE)
    [IsNoetherianRing (logDropCone x Y e N nY nE)] (i : Fin m) :
    logStratumMk (logDropCone x Y e N nY nE) (logDropConeE x Y e N nY nE)
        (logDropConeMk x Y e N nY nE (logGrRedMk x Y e N nY nE (logConeX x Y e N nY nE i))) ∈
      valuativeLevel (fun j => logStratumMk (logDropCone x Y e N nY nE) (logDropConeE x Y e N nY nE)
        (logDropConeMk x Y e N nY nE (logGrRedMk x Y e N nY nE
          (Ideal.Quotient.mk _ (logVertexY x Y e N nY nE j))))) (fun j => (nY j : ℝ)) N := by
  have : IsReduced (logStratum (logDropCone x Y e N nY nE) (logDropConeE x Y e N nY nE)) :=
    (Ideal.isRadical_iff_quotient_reduced _).1 (Ideal.radical_isRadical _)
  have h := logDropClassLift_level_of hS (logDropClassLiftChi x Y e N nY nE)
    (logDropClassLiftChi_E (x := x) (Y := Y) (e := e) (N := N) (nY := nY) (nE := nE)) i
  simp only [logDropClassLiftChi_apply] at h
  exact h

private theorem logDropClassLift_level_w (hS : IsLogConeData (e := e) p₀ N₀ x Y u N nY nE)
    [IsNoetherianRing (logDropCone x Y e N nY nE)] {w : Fin a → ℚ}
    (hwN : ∀ j, w j = (nY j : ℚ) / N) (i : Fin m) :
    logStratumMk (logDropCone x Y e N nY nE) (logDropConeE x Y e N nY nE)
        (logDropConeMk x Y e N nY nE (logGrRedMk x Y e N nY nE (logConeX x Y e N nY nE i))) ∈
      valuativeLevel (fun j => logStratumMk (logDropCone x Y e N nY nE) (logDropConeE x Y e N nY nE)
        (logDropConeMk x Y e N nY nE (logGrRedMk x Y e N nY nE
          (Ideal.Quotient.mk _ (logVertexY x Y e N nY nE j))))) (fun j => (w j : ℝ)) 1 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hS.N_pos
  have hw : (fun j => (nY j : ℝ)) = (N : ℝ) • (fun j => ((w j : ℚ) : ℝ)) := by
    funext j
    simp only [Pi.smul_apply, smul_eq_mul, hwN j, Rat.cast_div, Rat.cast_natCast]
    field_simp
  have h := logDropClassLift_level hS i
  rw [hw, valuativeLevel_smul_weights _ _ _ hN', div_self hN'.ne'] at h
  exact h

private theorem logDropClassLift_span_u (hS : IsLogConeData (e := e) p₀ N₀ x Y u N nY nE)
    [IsLocalRing (logDropCone x Y e N nY nE)]
    (hE : ∀ j, logDropConeE x Y e N nY nE j ∈ maximalIdeal (logDropCone x Y e N nY nE)) :
    Ideal.span (Set.range (fun i => logDropConeMk x Y e N nY nE
        (logGrRedMk x Y e N nY nE (logConeX x Y e N nY nE i))) ∪
      Set.range (fun j => logDropConeMk x Y e N nY nE
        (logGrRedMk x Y e N nY nE (Ideal.Quotient.mk _ (logVertexY x Y e N nY nE j)))) ∪
      Set.range (fun k => logDropConeMk x Y e N nY nE (algebraMap D (logGrRed x Y e N nY nE) (u k))) ∪
      Set.range (logDropConeE x Y e N nY nE)) = maximalIdeal (logDropCone x Y e N nY nE) := by
  have hu : (fun k => logDropConeMk x Y e N nY nE (algebraMap D (logGrRed x Y e N nY nE) (u k))) =
      fun k => logDropConeMk x Y e N nY nE (algebraMap (logConeBase x Y e N nY nE)
        (logGrRed x Y e N nY nE) (Ideal.Quotient.mk _ (u k))) := by
    funext k
    rw [logDropClassLift_base_mk, logDropClassLift_algebraMap_eq]
  rw [hu]
  exact le_antisymm (logDropClassLift_gens_le hS hE) (logDropClassLift_le_gens hS)

end DropBridgeClassLift

section DropBridgeClassLiftMain

variable {D : Type u} [CommRing D] [IsLocalRing D] {s m a f : ℕ} {x : Fin m → D} {Y : Fin a → D}
  {e : Fin s → D} {N : ℕ} {nY : Fin a → ℕ} {nE : Fin s → ℕ} {p₀ d : ℕ} {g : Gauge (d + 2)}
  {u : Fin f → D} {w : Fin a → ℚ}

theorem logDropClassLift_lift (hS : IsLogDropData (e := e) p₀ d g x Y u w N nY nE)
    [IsLocalRing (logDropCone x Y e N nY nE)]
    (hinv : logInv1 (logDropCone x Y e N nY nE) (logDropConeE x Y e N nY nE) g = logInv1 D e g) :
    IsLogGermLift (e := logDropConeE x Y e N nY nE) g
      (fun i => logDropConeMk x Y e N nY nE (logGrRedMk x Y e N nY nE (logConeX x Y e N nY nE i)))
      (fun j => logDropConeMk x Y e N nY nE
        (logGrRedMk x Y e N nY nE (Ideal.Quotient.mk _ (logVertexY x Y e N nY nE j))))
      (fun k => logDropConeMk x Y e N nY nE (algebraMap D (logGrRed x Y e N nY nE) (u k))) w := by
  have hSd := (logDropBridge_setting hS).1.toIsLogConeData
  have hG := logDropBridge_isLogGerm hS
  have := hG.1.isNoetherianRing
  exact ⟨logDropClassLift_span_u hSd hG.1.mem_maximalIdeal, hG.2.1.trans hS.lift.2.1,
    hS.lift.2.2.1, hS.lift.2.2.2.1.trans hinv.symm,
    fun i => logDropClassLift_level_w hSd hS.w_eq i⟩

end DropBridgeClassLiftMain

end LargeCharacteristic.Mixed

end
