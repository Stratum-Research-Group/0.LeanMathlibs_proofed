import LargeCharacteristic.Mixed.LogGerm.Compare
import LargeCharacteristic.Mixed.LogGerm.CompareLevels
import LargeCharacteristic.Mixed.LogGerm.Basic

noncomputable section

universe u

open scoped ENNReal Classical

open IsLocalRing

namespace LargeCharacteristic.Mixed

section CompareSplitLift

variable {D : Type u} [CommRing D] [IsLocalRing D] {s : ℕ} {e : Fin s → D}

private theorem logCompareSplit_monomial_mem {m a : ℕ} (x : Fin m → D) (Y : Fin a → D)
    (w : Fin a → ℚ) (ε : Fin s → ℝ) (α : Fin m → ℕ) (β : Fin a → ℕ) (γ : Fin s → ℕ) {r : ℝ}
    (hr : r ≤ ∑ i, (α i : ℝ) + ∑ j, (β j : ℝ) * (w j : ℝ) + ∑ j, (γ j : ℝ) * ε j) :
    (∏ i, x i ^ α i) * (∏ j, Y j ^ β j) * ∏ j, e j ^ γ j ∈
      logFiltration (e := e) x Y w ε r :=
  Ideal.subset_span ⟨α, β, γ, hr, rfl⟩

private theorem logCompareSplit_x_mem {m a : ℕ} (x : Fin m → D) (Y : Fin a → D)
    (w : Fin a → ℚ) (ε : Fin s → ℝ) (i : Fin m) : x i ∈ logFiltration (e := e) x Y w ε 1 := by
  have h := logCompareSplit_monomial_mem (e := e) x Y w ε (Pi.single i 1) 0 0 (r := 1)
    (by simp [Pi.single_apply])
  simpa [Pi.single_apply] using h

private theorem logCompareSplit_Y_mem {m a : ℕ} (x : Fin m → D) (Y : Fin a → D)
    (w : Fin a → ℚ) (ε : Fin s → ℝ) (j : Fin a) :
    Y j ∈ logFiltration (e := e) x Y w ε (w j) := by
  have h := logCompareSplit_monomial_mem (e := e) x Y w ε 0 (Pi.single j 1) 0 (r := (w j : ℝ))
    (by simp [Pi.single_apply])
  simpa [Pi.single_apply] using h

private theorem logCompareSplit_single_mem {m a : ℕ} {x : Fin m → D} {Y : Fin a → D}
    {N : ℕ} {nY : Fin a → ℕ} {nE : Fin s → ℕ} {w : Fin a → ℚ} (hN : 0 < N)
    (hw : ∀ j, w j = (nY j : ℚ) / N) (k : ℕ) {g : D}
    (hg : g ∈ logFiltration (e := e) x Y w (fun j => (nE j : ℝ) / N) ((k : ℝ) / N)) :
    AddMonoidAlgebra.single (fun _ : Fin 1 => -(k : ℤ)) g ∈ logVertexAlgebra x Y e N nY nE := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hw' : ∀ j, (w j : ℝ) = (nY j : ℝ) / N := fun j => by rw [hw j]; push_cast; rfl
  induction hg using Submodule.span_induction with
  | mem P hP =>
    obtain ⟨α, β, γ, hr, rfl⟩ := hP
    set W : ℕ := N * ∑ i, α i + ∑ j, β j * nY j + ∑ j, γ j * nE j with hW
    have hsum : ∑ i, (α i : ℝ) + ∑ j, (β j : ℝ) * (w j : ℝ) + ∑ j, (γ j : ℝ) * ((nE j : ℝ) / N) =
        (W : ℝ) / N := by
      rw [hW]
      push_cast
      rw [add_div, add_div, mul_div_cancel_left₀ _ hN'.ne', Finset.sum_div, Finset.sum_div]
      simp only [hw', mul_div_assoc]
    have hkW : k ≤ W := by
      have h1 : (k : ℝ) / N ≤ (W : ℝ) / N := by rw [← hsum]; exact hr
      have h2 : (k : ℝ) ≤ W := (div_le_div_iff_of_pos_right hN').1 h1
      exact_mod_cast h2
    have heq : AddMonoidAlgebra.single (fun _ : Fin 1 => -(k : ℤ))
        ((∏ i, x i ^ α i) * (∏ j, Y j ^ β j) * ∏ j, e j ^ γ j) =
        (∏ i, (logVertexX x Y e N nY nE i : Laurent D 1) ^ α i) *
        (∏ j, (logVertexY x Y e N nY nE j : Laurent D 1) ^ β j) *
        (∏ j, (logVertexE x Y e N nY nE j : Laurent D 1) ^ γ j) *
        (logVertexT x Y e N nY nE : Laurent D 1) ^ (W - k) := by
      have hX : ∀ i, (logVertexX x Y e N nY nE i : Laurent D 1) =
          AddMonoidAlgebra.single (fun _ => -(N : ℤ)) (x i) := fun i => rfl
      have hY : ∀ j, (logVertexY x Y e N nY nE j : Laurent D 1) =
          AddMonoidAlgebra.single (fun _ => -(nY j : ℤ)) (Y j) := fun j => rfl
      have hE : ∀ j, (logVertexE x Y e N nY nE j : Laurent D 1) =
          AddMonoidAlgebra.single (fun _ => -(nE j : ℤ)) (e j) := fun j => rfl
      have hT : (logVertexT x Y e N nY nE : Laurent D 1) =
          AddMonoidAlgebra.single (Pi.single 0 1) 1 := rfl
      simp only [hX, hY, hE, hT, AddMonoidAlgebra.single_pow, AddMonoidAlgebra.prod_single,
        AddMonoidAlgebra.single_mul_single, one_pow, mul_one]
      congr 1
      funext t
      have ht : t = 0 := Subsingleton.elim _ _
      subst ht
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.single_eq_same]
      have hWk : ((W - k : ℕ) : ℤ) = (W : ℤ) - k := Nat.cast_sub hkW
      rw [nsmul_eq_mul, hWk, hW]
      push_cast
      have e1 : ∑ x, α x • -(N : ℤ) + (N : ℤ) * ∑ x, ((α x : ℕ) : ℤ) = 0 := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_eq_zero fun x _ => by rw [nsmul_eq_mul]; ring
      have e2 : ∑ x, β x • -((nY x : ℕ) : ℤ) + ∑ x, ((β x : ℕ) : ℤ) * ((nY x : ℕ) : ℤ) = 0 := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_eq_zero fun x _ => by rw [nsmul_eq_mul]; ring
      have e3 : ∑ x, γ x • -((nE x : ℕ) : ℤ) + ∑ x, ((γ x : ℕ) : ℤ) * ((nE x : ℕ) : ℤ) = 0 := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_eq_zero fun x _ => by rw [nsmul_eq_mul]; ring
      linear_combination -e1 - e2 - e3
    rw [heq]
    refine mul_mem (mul_mem (mul_mem ?_ ?_) ?_) (pow_mem (logVertexT x Y e N nY nE).2 _)
    · exact prod_mem fun i _ => pow_mem (logVertexX x Y e N nY nE i).2 _
    · exact prod_mem fun j _ => pow_mem (logVertexY x Y e N nY nE j).2 _
    · exact prod_mem fun j _ => pow_mem (logVertexE x Y e N nY nE j).2 _
  | zero => simp
  | add _ _ _ _ h1 h2 => rw [AddMonoidAlgebra.single_add]; exact add_mem h1 h2
  | smul d g _ h =>
    rw [← AddMonoidAlgebra.smul_single]
    exact Subalgebra.smul_mem _ h d

private theorem logCompareSplit_vertex_le {m a m' a' : ℕ} {x : Fin m → D} {Y : Fin a → D}
    {x' : Fin m' → D} {Y' : Fin a' → D} {N : ℕ} {nY : Fin a → ℕ} {nY' : Fin a' → ℕ}
    {nE : Fin s → ℕ} {w : Fin a → ℚ} {w' : Fin a' → ℚ} (hN : 0 < N)
    (hw : ∀ j, w j = (nY j : ℚ) / N) (hw' : ∀ j, w' j = (nY' j : ℚ) / N)
    (hF : ∀ r : ℝ, logFiltration (e := e) x Y w (fun j => (nE j : ℝ) / N) r ≤
        logFiltration (e := e) x' Y' w' (fun j => (nE j : ℝ) / N) r) :
    logVertexAlgebra x Y e N nY nE ≤ logVertexAlgebra x' Y' e N nY' nE := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  refine Algebra.adjoin_le ?_
  rintro z (((hz | ⟨i, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩)
  · rw [Set.mem_singleton_iff] at hz
    subst hz
    exact (logVertexT x' Y' e N nY' nE).2
  · have h := hF 1 (logCompareSplit_x_mem (e := e) x Y w (fun j => (nE j : ℝ) / N) i)
    rw [← div_self hN'.ne'] at h
    exact logCompareSplit_single_mem hN hw' N h
  · have h := hF _ (logCompareSplit_Y_mem (e := e) x Y w (fun j => (nE j : ℝ) / N) j)
    have hwj : ((w j : ℚ) : ℝ) = ((nY j : ℕ) : ℝ) / N := by rw [hw j]; push_cast; rfl
    rw [hwj] at h
    exact logCompareSplit_single_mem hN hw' (nY j) h
  · exact (logVertexE x' Y' e N nY' nE j).2

private theorem logCompareSplit_nil_map {A B : Type*} [CommRing A] [CommRing B] (f : A ≃+* B) :
    nilradical B = Ideal.map (f : A →+* B) (nilradical A) := by
  ext y
  rw [Ideal.map_comap_of_equiv, Ideal.mem_comap, mem_nilradical, mem_nilradical]
  constructor
  · intro h
    exact h.map (f.symm : B →+* A)
  · intro h
    have := h.map (f : A →+* B)
    simpa using this

private theorem logCompareSplit_transfer {A B : Type*} [CommRing A] [CommRing B] [Algebra D A]
    [Algebra D B] (φ : A ≃ₐ[D] B) {EA : Fin s → A} {EB : Fin s → B} (hE : ∀ j, φ (EA j) = EB j)
    (G : Subalgebra D A)
    (h1 : Function.Bijective (MvPolynomial.eval₂Hom G.val.toRingHom EA))
    (h2 : Function.Bijective
      ((Ideal.Quotient.mk (Ideal.span (Set.range EA))).comp G.val.toRingHom)) :
    ∃ G' : Subalgebra D B, Function.Bijective (MvPolynomial.eval₂Hom G'.val.toRingHom EB) ∧
      Function.Bijective
        ((Ideal.Quotient.mk (Ideal.span (Set.range EB))).comp G'.val.toRingHom) := by
  let ψ : G ≃ₐ[D] G.map φ.toAlgHom := Subalgebra.equivMapOfInjective G φ.toAlgHom φ.injective
  have hψ : ∀ g : G, ((ψ g : G.map φ.toAlgHom) : B) = φ (g : A) := fun g => rfl
  let ψ' : MvPolynomial (Fin s) G ≃+* MvPolynomial (Fin s) (G.map φ.toAlgHom) :=
    MvPolynomial.mapEquiv (Fin s) ψ.toRingEquiv
  refine ⟨G.map φ.toAlgHom, ?_, ?_⟩
  · have key : ∀ p, MvPolynomial.eval₂Hom (G.map φ.toAlgHom).val.toRingHom EB (ψ' p) =
        φ (MvPolynomial.eval₂Hom G.val.toRingHom EA p) := by
      intro p
      have hring : (MvPolynomial.eval₂Hom (G.map φ.toAlgHom).val.toRingHom EB).comp
          (ψ' : MvPolynomial (Fin s) G →+* MvPolynomial (Fin s) (G.map φ.toAlgHom)) =
          (φ.toRingEquiv.toRingHom).comp (MvPolynomial.eval₂Hom G.val.toRingHom EA) := by
        refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
        · simp [ψ', hψ]
        · simp [ψ', hE]
      exact congrArg (fun F => F p) hring
    have hfun : ⇑(MvPolynomial.eval₂Hom (G.map φ.toAlgHom).val.toRingHom EB) =
        fun q => φ (MvPolynomial.eval₂Hom G.val.toRingHom EA (ψ'.symm q)) := by
      funext q
      rw [← key, RingEquiv.apply_symm_apply]
    rw [hfun]
    exact (φ.bijective.comp h1).comp ψ'.symm.bijective
  · have hJ : Ideal.span (Set.range EB) =
        Ideal.map (φ : A →+* B) (Ideal.span (Set.range EA)) := by
      rw [Ideal.map_span, ← Set.range_comp]
      congr 1
      ext y
      simp [hE]
    let χ := Ideal.quotientEquivAlg (Ideal.span (Set.range EA)) (Ideal.span (Set.range EB)) φ hJ
    have hfun : ⇑((Ideal.Quotient.mk (Ideal.span (Set.range EB))).comp
        (G.map φ.toAlgHom).val.toRingHom) =
        fun g => χ ((Ideal.Quotient.mk (Ideal.span (Set.range EA))).comp G.val.toRingHom
          (ψ.symm g)) := by
      funext g
      obtain ⟨g, rfl⟩ := ψ.surjective g
      simp only [AlgEquiv.symm_apply_apply, RingHom.comp_apply]
      simp [χ, hψ]
    rw [hfun]
    exact (χ.bijective.comp h2).comp ψ.symm.bijective

private theorem logCompareSplit_equiv {m a m' a' : ℕ} {x : Fin m → D} {Y : Fin a → D}
    {x' : Fin m' → D} {Y' : Fin a' → D} {N : ℕ} {nY : Fin a → ℕ} {nY' : Fin a' → ℕ}
    {nE : Fin s → ℕ} (h : logVertexAlgebra x Y e N nY nE = logVertexAlgebra x' Y' e N nY' nE) :
    ∃ φ : logGrRed x Y e N nY nE ≃ₐ[D] logGrRed x' Y' e N nY' nE,
      ∀ j, φ (logGrRedE x Y e N nY nE j) = logGrRedE x' Y' e N nY' nE j := by
  let φ₀ := Subalgebra.equivOfEq _ _ h
  have hT : Ideal.span {logVertexT x' Y' e N nY' nE} =
      Ideal.map (φ₀ : logVertexAlgebra x Y e N nY nE →+* logVertexAlgebra x' Y' e N nY' nE)
        (Ideal.span {logVertexT x Y e N nY nE}) := by
    rw [Ideal.map_span, Set.image_singleton]
    rfl
  let φ₁ : logGr x Y e N nY nE ≃ₐ[D] logGr x' Y' e N nY' nE :=
    Ideal.quotientEquivAlg _ _ φ₀ hT
  let φ₂ : logGrRed x Y e N nY nE ≃ₐ[D] logGrRed x' Y' e N nY' nE :=
    Ideal.quotientEquivAlg _ _ φ₁ (logCompareSplit_nil_map φ₁.toRingEquiv)
  refine ⟨φ₂, fun j => ?_⟩
  rfl

end CompareSplitLift

section CompareSplit

variable {D : Type u} [CommRing D] [IsLocalRing D] {s : ℕ} {e : Fin s → D} {p₀ N₀ : ℕ}
  {Ng : ℕ} (g : Gauge Ng) {m a f : ℕ} {x : Fin m → D} {Y : Fin a → D} {u : Fin f → D}
  {w : Fin a → ℚ} {N : ℕ} {nY : Fin a → ℕ} {nE : Fin s → ℕ}

theorem logCompare_split_of_lift (hS : IsLogConeSetting (e := e) g p₀ N₀ x Y u w N nY nE)
    [NeZero Ng] (hNg : Ng = N₀) (hg : g.Good (ringChar (ResidueField D)))
    (hpos : ∀ j, 0 < nE j) {m' a' f' : ℕ} {x' : Fin m' → D} {Y' : Fin a' → D} {u' : Fin f' → D}
    {w' : Fin a' → ℚ} (hL' : IsLogGermLift (e := e) g x' Y' u' w') {t₀ : ℝ} (ht₀ : 1 < t₀)
    (hmem : (fun j => (nE j : ℝ) / N / t₀) ∈ logOmega (e := e) x' Y' w') :
    ∃ G'' : Subalgebra D (logGrRed x Y e N nY nE),
      Function.Bijective (MvPolynomial.eval₂Hom G''.val.toRingHom (logGrRedE x Y e N nY nE)) ∧
      Function.Bijective ((Ideal.Quotient.mk (Ideal.span (Set.range (logGrRedE x Y e N nY nE)))).comp
        G''.val.toRingHom) := by
  have hD := hS.germ
  have hL := hS.lift
  have hN : 0 < N := hS.N_pos
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have ht0 : (0 : ℝ) < t₀ := by linarith

  have hweights : ∀ {a₁ : ℕ} (nY₁ : Fin a₁ → ℕ) (w₁ : Fin a₁ → ℚ),
      (∀ j, w₁ j = (nY₁ j : ℚ) / N) →
      Fin.append (fun j => (nY₁ j : ℝ)) (fun j => (nE j : ℝ)) =
        (N : ℝ) • Fin.append (fun j => ((w₁ j : ℚ) : ℝ)) (fun j => (nE j : ℝ) / N) := by
    intro a₁ nY₁ w₁ hw₁
    funext k
    refine Fin.addCases (fun j => ?_) (fun j => ?_) k
    · simp only [Fin.append_left, Pi.smul_apply, smul_eq_mul, hw₁ j, Rat.cast_div,
        Rat.cast_natCast]
      field_simp
    · simp only [Fin.append_right, Pi.smul_apply, smul_eq_mul]
      field_simp

  have hε : (fun j => (nE j : ℝ) / N) ∈ logOmega (e := e) x Y w := by
    refine ⟨fun j => by positivity, fun i => ?_⟩
    have h := hS.mem i
    rw [hweights nY w hS.w_eq, valuativeLevel_smul_weights _ _ _ hN', div_self hN'.ne'] at h
    exact h
  have hε' : (fun j => (nE j : ℝ) / N) ∈ logOmega (e := e) x' Y' w' := by
    have h := logOmega_add_nonneg (e := e) hmem
      (δ := fun j => (nE j : ℝ) / N - (nE j : ℝ) / N / t₀) (fun j => by
        have : (nE j : ℝ) / N / t₀ ≤ (nE j : ℝ) / N := div_le_self (by positivity) ht₀.le
        linarith)
    convert h using 1
    funext j
    simp

  have hlev := logCompare_levels g hD hL hNg hg hL' hε hε'
  have hx' : ∀ i, x' i ∈ logFiltration (e := e) x Y w (fun j => (nE j : ℝ) / N) 1 := by
    intro i
    rw [← logLevel_eq_logFiltration g hD hL hε one_pos le_rfl, hlev 1]
    exact hε'.2 i
  have hY' : ∀ j, Y' j ∈ logFiltration (e := e) x Y w (fun j => (nE j : ℝ) / N) (w' j) := by
    intro j
    have h0 : (0 : ℝ) < (w' j : ℝ) := by exact_mod_cast (hL'.2.2.1 j).1
    have h1 : ((w' j : ℚ) : ℝ) ≤ 1 := by exact_mod_cast (hL'.2.2.1 j).2
    rw [← logLevel_eq_logFiltration g hD hL hε h0 h1, hlev,
      logLevel_eq_logFiltration g hD hL' hε' h0 h1]
    exact logCompareSplit_Y_mem (e := e) x' Y' w' _ j
  have hF := (logCompare_change g hS hNg hg hL' hx' hY').2.2

  have hcard : ∀ {a₁ f₁ : ℕ} {x₁ : Fin m' → D} {Y₁ : Fin a₁ → D} {u₁ : Fin f₁ → D}
      {w₁ : Fin a₁ → ℚ}, IsLogGermLift (e := e) g x₁ Y₁ u₁ w₁ → Fintype.card (Fin a₁) ≤ Ng := by
    intro a₁ f₁ x₁ Y₁ u₁ w₁ hL₁
    obtain ⟨n, hn, hdim, -⟩ := hD.equidimensional
    have h := hL₁.2.1
    rw [hdim] at h
    have h' : n = a₁ + f₁ + s := by exact_mod_cast h
    rw [Fintype.card_fin, hNg]
    omega
  have hcard' : ∀ {a₁ f₁ : ℕ} {x₁ : Fin m → D} {Y₁ : Fin a₁ → D} {u₁ : Fin f₁ → D}
      {w₁ : Fin a₁ → ℚ}, IsLogGermLift (e := e) g x₁ Y₁ u₁ w₁ → Fintype.card (Fin a₁) ≤ Ng := by
    intro a₁ f₁ x₁ Y₁ u₁ w₁ hL₁
    obtain ⟨n, hn, hdim, -⟩ := hD.equidimensional
    have h := hL₁.2.1
    rw [hdim] at h
    have h' : n = a₁ + f₁ + s := by exact_mod_cast h
    rw [Fintype.card_fin, hNg]
    omega
  have hpsi : g.psi (fun j => (w j : ℝ)) = g.psi (fun j => (w' j : ℝ)) := by
    have h1 := hL.2.2.2.1
    rw [← hL'.2.2.2.1] at h1
    exact (ENNReal.ofReal_eq_ofReal_iff (g.psi_nonneg fun j => by exact_mod_cast (hL.2.2.1 j).1.le)
      (g.psi_nonneg fun j => by exact_mod_cast (hL'.2.2.1 j).1.le)).1 h1
  obtain ⟨σ, hσ⟩ := g.psi_eq_psi_of_rational (fun j => by exact_mod_cast (hL.2.2.1 j).1.le)
    (fun j => by exact_mod_cast (hL'.2.2.1 j).1.le) (fun j => ⟨w j, rfl⟩) (fun j => ⟨w' j, rfl⟩)
    (hcard' hL) (hcard hL') hpsi
  have hw'pos : ∀ t, (0 : ℝ) < (w' t : ℝ) := fun t => by exact_mod_cast (hL'.2.2.1 t).1
  let nY' : Fin a' → ℕ := fun t => nY (σ.symm ⟨t, hw'pos t⟩).1
  have hw'N : ∀ t, w' t = (nY' t : ℚ) / N := by
    intro t
    have h := hσ (σ.symm ⟨t, hw'pos t⟩)
    rw [Equiv.apply_symm_apply] at h
    have h2 : (w' t : ℝ) = ((w (σ.symm ⟨t, hw'pos t⟩).1 : ℚ) : ℝ) := h
    have h3 : w' t = w (σ.symm ⟨t, hw'pos t⟩).1 := by exact_mod_cast h2
    rw [h3, hS.w_eq]

  have hS' : IsLogConeSetting (e := e) g p₀ N₀ x' Y' u' w' N nY' nE :=
    { germ := hD
      preLift := hL'.isLogPreLift g hD
      N_pos := hN
      nY_pos := fun t => by
        have h := (hL'.2.2.1 t).1
        rw [hw'N t] at h
        have hNq : (0 : ℚ) < N := by exact_mod_cast hN
        exact_mod_cast (div_pos_iff_of_pos_right hNq).1 h
      mem := fun i => by
        rw [hweights nY' w' hw'N, valuativeLevel_smul_weights _ _ _ hN', div_self hN'.ne']
        exact hε'.2 i
      allowed := hS.allowed
      lift := hL'
      w_eq := hw'N }
  obtain ⟨h1, h2⟩ := logCompare_split g hS' hpos ht₀ hmem
  have hB : logVertexAlgebra x' Y' e N nY' nE = logVertexAlgebra x Y e N nY nE :=
    le_antisymm (logCompareSplit_vertex_le hN hw'N hS.w_eq fun r => (hF r).le)
      (logCompareSplit_vertex_le hN hS.w_eq hw'N fun r => (hF r).ge)
  obtain ⟨φ, hφ⟩ := logCompareSplit_equiv hB
  exact logCompareSplit_transfer φ hφ _ h1 h2

end CompareSplit

end LargeCharacteristic.Mixed

end
