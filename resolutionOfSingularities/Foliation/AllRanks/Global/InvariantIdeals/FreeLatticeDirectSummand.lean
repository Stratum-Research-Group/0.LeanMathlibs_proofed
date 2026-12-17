import Foliation.AllRanks.Global.InvariantIdeals.HermiteBasis
import Foliation.AllRanks.Global.InvariantIdeals.DualBasisCriterion
import Foliation.AllRanks.Global.InvariantIdeals.BaseChangeOfFoliation

universe u

set_option synthInstance.maxHeartbeats 400000

namespace Foliation.AllRanks.Global.InvariantIdeals

open Statement.RationalCharts
open Statement.CompleteModels

section W

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

lemma intermediateField_smul_eq (K' : IntermediateField k E) (c : K') (θ : Derivation k E E) :
    (c • θ : Derivation k E E) = (c : E) • θ := Derivation.ext fun _ => rfl

def derivationsOfSubfield (K' : IntermediateField k E) : Submodule K' (Derivation k E E) where
  carrier := derivationsPreserving K'
  add_mem' {θ η} hθ hη := fun a ha => by
    rw [Derivation.add_apply]
    exact K'.add_mem (hθ a ha) (hη a ha)
  zero_mem' := fun a _ => by
    rw [Derivation.zero_apply]
    exact K'.zero_mem
  smul_mem' c θ hθ := fun a ha => by
    rw [intermediateField_smul_eq, Derivation.smul_apply, smul_eq_mul]
    exact K'.mul_mem c.2 (hθ a ha)

def restrictDerivationSubfield (K' : IntermediateField k E) (θ : Derivation k E E) (hθ : θ ∈ derivationsPreserving K') : Derivation k K' K' where
  toFun x := ⟨θ x, hθ x x.2⟩
  map_add' x y := by
    apply Subtype.ext
    simp
  map_smul' r x := by
    apply Subtype.ext
    simp
  map_one_eq_zero' := by
    apply Subtype.ext
    simp
  leibniz' x y := by
    apply Subtype.ext
    simp [Derivation.leibniz, smul_eq_mul]

lemma restrictDerivationSubfield_apply (K' : IntermediateField k E) (θ : Derivation k E E) (hθ : θ ∈ derivationsPreserving K') (x : K') :
    ((restrictDerivationSubfield K' θ hθ x : K') : E) = θ x := rfl

lemma valuationRingIn_of_valuationMaximalIdealIn (K' : IntermediateField k E) (μ : AddValuation K' (WithTop ℤ)) {x : E}
    (hx : x ∈ valuationMaximalIdealIn K' μ) : x ∈ valuationRingIn K' μ :=
  ⟨hx.1, le_of_lt hx.2⟩

lemma valuationMaximalIdealIn_add (K' : IntermediateField k E) (μ : AddValuation K' (WithTop ℤ)) {x y : E}
    (hx : x ∈ valuationMaximalIdealIn K' μ) (hy : y ∈ valuationMaximalIdealIn K' μ) : x + y ∈ valuationMaximalIdealIn K' μ := by
  obtain ⟨hx, vx⟩ := hx
  obtain ⟨hy, vy⟩ := hy
  refine ⟨K'.add_mem hx hy, ?_⟩
  have : (⟨x + y, K'.add_mem hx hy⟩ : K') = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
  rw [this]
  exact lt_of_lt_of_le (lt_min vx vy) (AddValuation.map_add μ _ _)

lemma valuationRingIn_mul_valuationMaximalIdealIn (K' : IntermediateField k E) (μ : AddValuation K' (WithTop ℤ)) {x y : E}
    (hx : x ∈ valuationRingIn K' μ) (hy : y ∈ valuationMaximalIdealIn K' μ) : x * y ∈ valuationMaximalIdealIn K' μ := by
  obtain ⟨hx, vx⟩ := hx
  obtain ⟨hy, vy⟩ := hy
  refine ⟨K'.mul_mem hx hy, ?_⟩
  have : (⟨x * y, K'.mul_mem hx hy⟩ : K') = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
  rw [this, AddValuation.map_mul]
  exact lt_of_lt_of_le vy (le_add_of_nonneg_left vx)

lemma valuationLogDerivations_add (K' : IntermediateField k E) (μ : AddValuation K' (WithTop ℤ)) {θ η : Derivation k E E}
    (hθ : θ ∈ valuationLogDerivations K' μ) (hη : η ∈ valuationLogDerivations K' μ) : θ + η ∈ valuationLogDerivations K' μ := by
  refine ⟨(derivationsOfSubfield K').add_mem hθ.1 hη.1, fun x hx => ?_, fun x hx => ?_⟩
  · rw [Derivation.add_apply]
    exact valuationRingIn_add K' μ (hθ.2.1 x hx) (hη.2.1 x hx)
  · rw [Derivation.add_apply]
    exact valuationMaximalIdealIn_add K' μ (hθ.2.2 x hx) (hη.2.2 x hx)

lemma valuationLogDerivations_smul (K' : IntermediateField k E) (μ : AddValuation K' (WithTop ℤ)) (c : K') (hc : 0 ≤ μ c)
    {θ : Derivation k E E} (hθ : θ ∈ valuationLogDerivations K' μ) : (c : E) • θ ∈ valuationLogDerivations K' μ := by
  have hcO : (c : E) ∈ valuationRingIn K' μ := ⟨c.2, hc⟩
  refine ⟨fun a ha => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rw [Derivation.smul_apply, smul_eq_mul]
    exact K'.mul_mem c.2 (hθ.1 a ha)
  · rw [Derivation.smul_apply, smul_eq_mul]
    exact valuationRingIn_mul K' μ hcO (hθ.2.1 x hx)
  · rw [Derivation.smul_apply, smul_eq_mul]
    exact valuationRingIn_mul_valuationMaximalIdealIn K' μ hcO (hθ.2.2 x hx)

lemma val_pos_of_bound {L : Type*} [Field L] (μ : AddValuation L (WithTop ℤ)) (u y : L) (M : ℤ)
    (hu : μ u = ((1 - M : ℤ) : WithTop ℤ)) (hy : (M : WithTop ℤ) ≤ μ y) : 0 < μ (u * y) := by
  rw [AddValuation.map_mul, hu]
  cases h : μ y with
  | top => simp
  | coe n =>
    rw [h] at hy
    have : M ≤ n := by exact_mod_cast hy
    rw [← WithTop.coe_add]
    exact_mod_cast (by omega : (0 : ℤ) < 1 - M + n)

variable [CharZero k]

theorem linearIndependent_of_subfield_independent (K K' : IntermediateField k E) (hK : Algebra.IsAlgebraic K E) (hKK' : K ≤ K')
    {ι : Type*} [Fintype ι] (η : ι → Derivation k E E) (hη : ∀ i, η i ∈ derivationsPreserving K')
    (hind : ∀ c : ι → K', ∑ i, (c i : E) • η i = 0 → ∀ i, c i = 0) : LinearIndependent E η := by
  refine linearIndependent_extensions K' (fun i => restrictDerivationSubfield K' (η i) (hη i)) ?_ η (fun i a => rfl)
  rw [Fintype.linearIndependent_iff]
  intro c hc
  apply hind c
  apply derivation_ext_of_algebraic K hK
  intro a
  have h1 := congrArg (fun D : Derivation k K' K' => ((D ⟨(a : E), hKK' a.2⟩ : K') : E)) hc
  simp only [derivation_finsetSum_apply, Derivation.smul_apply, Derivation.zero_apply, smul_eq_mul,
    IntermediateField.coe_sum, IntermediateField.coe_mul, IntermediateField.coe_zero, restrictDerivationSubfield_apply] at h1
  rw [derivation_finsetSum_apply, Derivation.zero_apply]
  simp only [Derivation.smul_apply, smul_eq_mul]
  exact h1

theorem derivation_eq_zero_of_vanish_generators (K K' : IntermediateField k E) (hK : Algebra.IsAlgebraic K E) (hKK' : K ≤ K')
    (A : Subalgebra k K') (t : Finset K') (ht : Algebra.adjoin k (t : Set K') = A)
    (hfr : ∀ x : K', ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b) (θ : Derivation k E E)
    (hgen : ∀ g ∈ t, θ ((g : K') : E) = 0) : θ = 0 := by
  have hA : ∀ a : K', a ∈ A → θ (a : E) = 0 := by
    intro a ha
    rw [← ht] at ha
    induction ha using Algebra.adjoin_induction with
    | mem x hx => exact hgen x hx
    | algebraMap r =>
      have : ((algebraMap k K' r : K') : E) = algebraMap k E r := rfl
      rw [this, Derivation.map_algebraMap]
    | add x y _ _ hx hy =>
      rw [IntermediateField.coe_add, map_add, hx, hy, add_zero]
    | mul x y _ _ hx hy =>
      rw [IntermediateField.coe_mul, Derivation.leibniz, hx, hy, smul_zero, smul_zero, add_zero]
  have hK' : ∀ x : K', θ (x : E) = 0 := by
    intro x
    obtain ⟨a, ha, b, hbA, hb0, rfl⟩ := hfr x
    have hb' : (b : E) ≠ 0 := fun h => hb0 (Subtype.ext h)
    have h1 : θ (a : E) = 0 := hA a ha
    have h2 : θ (b : E) = 0 := hA b hbA
    have hab : (a : E) = ((a / b : K') : E) * (b : E) := by
      rw [IntermediateField.coe_div]
      field_simp
    have h3 := congrArg θ hab
    rw [Derivation.leibniz, h1, h2, smul_zero, zero_add, smul_eq_mul] at h3
    rcases mul_eq_zero.1 h3.symm with h | h
    · exact absurd h hb'
    · exact h
  exact derivation_ext_of_algebraic K hK θ 0 (fun a => by rw [hK' ⟨a, hKK' a.2⟩]; rfl)

end W

set_option maxHeartbeats 1000000 in

theorem lmu_free_directSummand : LatticeFreeDirectSummand.{u} := by
  classical
  intro k E _ _ _ _ _ _ K hK F K' hKK' μ hdiv
  haveI : Module.Finite K F := finite_foliation_of_isDivisorial K K' hK hKK' μ hdiv F
  obtain ⟨θF, hθFind, hθFiff⟩ := extendedFoliation_inter_derivationsPreserving K K' hK hKK' F
  have hθFboth : ∀ i, θF i ∈ extendedFoliation K F ∧ θF i ∈ derivationsPreserving K' := fun i =>
    (hθFiff (θF i)).2 ⟨fun j => if j = i then 1 else 0, fun j => by
      show (if j = i then (1 : E) else 0) ∈ K'
      split_ifs
      · exact K'.one_mem
      · exact K'.zero_mem, by simp [ite_smul]⟩
  let vF : Fin (Module.finrank K F) → derivationsOfSubfield K' := fun i => ⟨θF i, (hθFboth i).2⟩
  have hvF : LinearIndependent K' vF := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h1 : ∑ j, (c j : E) • θF j = 0 := by
      have := congrArg Subtype.val hc
      simpa [vF, Submodule.coe_sum, intermediateField_smul_eq] using this
    exact Subtype.ext ((Fintype.linearIndependent_iff.1 hθFind) _ h1 i)

  obtain ⟨A, hfg, _, hfr, P, hP, _, hloc⟩ := hdiv.2.2
  have h1P : (1 : A) ∉ P := fun h => hP.ne_top ((Ideal.eq_top_iff_one _).2 h)
  have hAO : ∀ a ∈ A, 0 ≤ μ a := by
    intro a ha
    have : a ∈ localizationSet k A P := ⟨⟨a, ha⟩, 1, h1P, by simp⟩
    rw [← hloc] at this
    exact this
  obtain ⟨t, ht⟩ := hfg
  let ev : derivationsOfSubfield K' →ₗ[K'] (t → K') :=
    { toFun := fun θ g => ⟨(θ : Derivation k E E) ((g : K') : E), θ.2 _ (g : K').2⟩
      map_add' := fun θ η => by
        funext g
        apply Subtype.ext
        simp
      map_smul' := fun c θ => by
        funext g
        apply Subtype.ext
        simp [intermediateField_smul_eq] }
  have hev_apply : ∀ θ : derivationsOfSubfield K', ∀ g : t, ((ev θ g : K') : E) = (θ : Derivation k E E) ((g : K') : E) :=
    fun _ _ => rfl
  have hev : Function.Injective ev := by
    intro θ η h
    have : (θ : Derivation k E E) - η = 0 := derivation_eq_zero_of_vanish_generators K K' hK hKK' A t ht hfr _ (fun g hg => by
      have := congrArg (fun v => ((v ⟨g, hg⟩ : K') : E)) h
      simp only [hev_apply] at this
      rw [Derivation.sub_apply, sub_eq_zero]
      exact this)
    exact Subtype.ext (sub_eq_zero.1 this)
  haveI : FiniteDimensional K' (derivationsOfSubfield K') := Module.Finite.of_injective ev hev

  let B := Module.Basis.sumExtend hvF
  have hBinl : ∀ i, B (Sum.inl i) = vF i := fun i => by
    simp only [B, Module.Basis.sumExtend, Module.Basis.reindex_apply, Module.Basis.coe_extend]
    rfl
  have hfinB : Finite (Fin (Module.finrank K F) ⊕ Module.Basis.sumExtendIndex hvF) := Module.Finite.finite_basis B
  have hfinJ : Finite (Module.Basis.sumExtendIndex hvF) := Finite.of_injective (β := Fin (Module.finrank K F) ⊕ Module.Basis.sumExtendIndex hvF) Sum.inr Sum.inr_injective
  letI : Fintype (Module.Basis.sumExtendIndex hvF) := Fintype.ofFinite _
  let nJ := Fintype.card (Module.Basis.sumExtendIndex hvF)
  let eJ : Module.Basis.sumExtendIndex hvF ≃ Fin nJ := Fintype.equivFin _
  let σ : Fin (nJ + Module.finrank K F) ≃ (Fin (Module.finrank K F) ⊕ Module.Basis.sumExtendIndex hvF) :=
    finSumFinEquiv.symm.trans ((Equiv.sumCongr eJ.symm (Equiv.refl _)).trans (Equiv.sumComm _ _))
  have hσnat : ∀ i, σ (Fin.natAdd nJ i) = Sum.inl i := fun i => by simp [σ]
  have hσcast : ∀ j, σ (Fin.castAdd (Module.finrank K F) j) = Sum.inr (eJ.symm j) := fun j => by simp [σ]
  let η : Fin (nJ + Module.finrank K F) → Derivation k E E := fun j => (B (σ j) : Derivation k E E)
  have hηW : ∀ j, η j ∈ derivationsPreserving K' := fun j => (B (σ j)).2
  have hηnat : ∀ i, η (Fin.natAdd nJ i) = θF i := fun i => by
    show ((B (σ (Fin.natAdd nJ i)) : Derivation k E E)) = θF i
    rw [hσnat, hBinl]
  have hηind : LinearIndependent E η := by
    refine linearIndependent_of_subfield_independent K K' hK hKK' η hηW (fun c hc => ?_)
    have h1 : ∑ j, c j • B (σ j) = 0 := by
      apply Subtype.ext
      have h2 : ((∑ j, c j • B (σ j) : derivationsOfSubfield K') : Derivation k E E) = ∑ j, (c j : E) • η j := by
        rw [Submodule.coe_sum]
        exact Finset.sum_congr rfl (fun j _ => intermediateField_smul_eq K' (c j) _)
      exact h2.trans hc
    exact (Fintype.linearIndependent_iff.1 (B.linearIndependent.comp σ σ.injective)) c h1
  let crd : derivationsOfSubfield K' → Fin (nJ + Module.finrank K F) → K' := fun θ j => B.repr θ (σ j)
  let ψ : (Fin (nJ + Module.finrank K F) → K') → Derivation k E E := fun v => ∑ j, ((v j : K') : E) • η j
  have hψcrd : ∀ θ : derivationsOfSubfield K', ψ (crd θ) = θ := by
    intro θ
    show ∑ j, ((B.repr θ (σ j) : K') : E) • η j = θ
    conv_rhs => rw [← B.sum_repr θ]
    rw [Submodule.coe_sum, ← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Submodule.coe_smul, intermediateField_smul_eq]
  have hψlin : ∀ {n : ℕ} (c : Fin n → K') (b : Fin n → Fin (nJ + Module.finrank K F) → K'),
      ψ (∑ i, c i • b i) = ∑ i, (c i : E) • ψ (b i) := by
    intro n c b
    simp only [ψ, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [sum_smul_apply, IntermediateField.coe_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [IntermediateField.coe_mul]

  let Λc : Set (Fin (nJ + Module.finrank K F) → K') :=
    {v | ∃ θ : derivationsOfSubfield K', (θ : Derivation k E E) ∈ valuationLogDerivations K' μ ∧ v = crd θ}
  have hadd : ∀ x ∈ Λc, ∀ y ∈ Λc, x + y ∈ Λc := by
    rintro _ ⟨θ, hθ, rfl⟩ _ ⟨θ', hθ', rfl⟩
    refine ⟨θ + θ', valuationLogDerivations_add K' μ hθ hθ', ?_⟩
    funext j
    simp [crd]
  have hsmul : ∀ c : K', 0 ≤ μ c → ∀ x ∈ Λc, c • x ∈ Λc := by
    rintro c hc _ ⟨θ, hθ, rfl⟩
    refine ⟨c • θ, ?_, ?_⟩
    · rw [Submodule.coe_smul, intermediateField_smul_eq]
      exact valuationLogDerivations_smul K' μ c hc hθ
    · funext j
      simp [crd]
  have hbd : ∃ M : ℤ, ∀ x ∈ Λc, ∀ i, (M : WithTop ℤ) ≤ μ (x i) := by
    obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective ev (LinearMap.ker_eq_bot.2 hev)
    let w : Fin (nJ + Module.finrank K F) → t → K' := fun j s => B.repr (g (fun s' => if s = s' then 1 else 0)) (σ j)
    have hcrd : ∀ θ : derivationsOfSubfield K', ∀ j, crd θ j = ∑ s, ev θ s * w j s := by
      intro θ j
      have h1 : θ = g (ev θ) := by
        rw [← LinearMap.comp_apply, hg, LinearMap.id_apply]
      show B.repr θ (σ j) = _
      conv_lhs => rw [h1, pi_eq_sum_univ (ev θ)]
      simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul, w]
    choose nw hnw using fun p : Fin (nJ + Module.finrank K F) × t => exists_le_val μ (w p.1 p.2)
    obtain ⟨M0, -, hM0⟩ := exists_common_lower_bound nw
    refine ⟨M0, ?_⟩
    rintro _ ⟨θ, hθ, rfl⟩ j
    rw [hcrd θ j]
    refine val_sum_ge μ _ _ _ (fun s _ => ?_)
    have hsA : ((s : K')) ∈ A := by
      rw [← ht]
      exact Algebra.subset_adjoin s.2
    have hsO : (((s : K') : E)) ∈ valuationRingIn K' μ := ⟨(s : K').2, hAO _ hsA⟩
    obtain ⟨_, hv⟩ := hθ.2.1 _ hsO
    rw [AddValuation.map_mul]
    have hMw : ((M0 : ℤ) : WithTop ℤ) ≤ ((nw (j, s) : ℤ) : WithTop ℤ) := by exact_mod_cast hM0 (j, s)
    have := add_le_add hv (le_trans hMw (hnw (j, s)))
    rwa [zero_add] at this
  have hfull : ∀ j, ∃ c : K', c ≠ 0 ∧ (Pi.single j c : Fin (nJ + Module.finrank K F) → K') ∈ Λc := by
    intro j
    obtain ⟨M, hM⟩ := restrictDerivationFun_bounded_on_valuationRing K' μ hdiv (η j) (hηW j)
    obtain ⟨u, hu⟩ := hdiv.2.1 (1 - M)
    have hu0 : u ≠ 0 := by
      intro h
      rw [h, AddValuation.map_zero] at hu
      exact WithTop.top_ne_coe hu
    have hpos : ∀ x ∈ valuationRingIn K' μ, (u : E) * η j x ∈ valuationMaximalIdealIn K' μ := by
      rintro x ⟨hx, vx⟩
      have hmem : (u : E) * η j x ∈ K' := K'.mul_mem u.2 (hηW j x hx)
      refine ⟨hmem, ?_⟩
      have : (⟨(u : E) * η j x, hmem⟩ : K') = u * restrictDerivationFun K' (η j) (hηW j) ⟨x, hx⟩ := rfl
      rw [this]
      exact val_pos_of_bound μ u _ M hu (hM ⟨x, hx⟩ vx)
    refine ⟨u, hu0, u • B (σ j), ?_, ?_⟩
    · rw [Submodule.coe_smul, intermediateField_smul_eq]
      refine ⟨fun a ha => ?_, fun x hx => ?_, fun x hx => ?_⟩
      · rw [Derivation.smul_apply, smul_eq_mul]
        exact K'.mul_mem u.2 (hηW j a ha)
      · rw [Derivation.smul_apply, smul_eq_mul]
        exact valuationRingIn_of_valuationMaximalIdealIn K' μ (hpos x hx)
      · rw [Derivation.smul_apply, smul_eq_mul]
        exact hpos x (valuationRingIn_of_valuationMaximalIdealIn K' μ hx)
    · funext j'
      simp only [crd, map_smul, Module.Basis.repr_self, Finsupp.smul_apply, smul_eq_mul]
      by_cases h : j' = j
      · subst h
        simp
      · have : σ j ≠ σ j' := fun e => h (σ.injective e).symm
        simp [Finsupp.single_apply, this, h]
  obtain ⟨b, hbΛ, htri, hdiag, hspan⟩ := exists_hermite_basis μ _ Λc hadd hsmul hbd hfull

  let δf : Fin (nJ + Module.finrank K F) → Derivation k E E := fun i => ψ (b i)
  let e : (Fin (Module.finrank K F) ⊕ Fin nJ) ≃ Fin (nJ + Module.finrank K F) :=
    (Equiv.sumComm _ _).trans finSumFinEquiv
  have he_inl : ∀ i, e (Sum.inl i) = Fin.natAdd nJ i := fun i => by simp [e]
  have hδfΛ : ∀ i, δf i ∈ valuationLogDerivations K' μ := by
    intro i
    obtain ⟨θ, hθ, he'⟩ := hbΛ i
    show ψ (b i) ∈ _
    rw [he', hψcrd]
    exact hθ
  have hδfind : LinearIndependent E δf := by
    rw [Fintype.linearIndependent_iff]
    intro y hy
    have h1 : ∑ j, (∑ i, y i * ((b i j : K') : E)) • η j = 0 := by
      rw [← hy]
      simp only [δf, ψ, Finset.smul_sum, smul_smul, Finset.sum_smul]
      rw [Finset.sum_comm]
    have h2 := (Fintype.linearIndependent_iff.1 hηind) _ h1
    exact fun i => triangular_solution_eq_zero (R := E) (fun i j => ((b i j : K') : E))
      (fun i j hji => by simp [htri i j hji])
      (fun i h => hdiag i (Subtype.ext h)) y _ (fun j _ => h2 j) i i.2
  have hspanE : ∀ θ (hθ : θ ∈ valuationLogDerivations K' μ), ∃ c : Fin (nJ + Module.finrank K F) → K', (∀ i, 0 ≤ μ (c i)) ∧
      crd ⟨θ, hθ.1⟩ = ∑ i, c i • b i ∧ θ = ∑ i, (c i : E) • δf i := by
    intro θ hθ
    obtain ⟨c, hc, hce⟩ := hspan _ ⟨⟨θ, hθ.1⟩, hθ, rfl⟩
    refine ⟨c, hc, hce, ?_⟩
    have := hψcrd ⟨θ, hθ.1⟩
    rw [hce, hψlin] at this
    exact this.symm
  refine ⟨nJ, δf ∘ e, (linearIndependent_equiv e).2 hδfind, fun i => hδfΛ (e i), ?_, ?_, ?_⟩
  · intro θ hθ
    obtain ⟨c, hc, -, hθe⟩ := hspanE θ hθ
    exact ⟨_, fun i => (c i : E), δf, fun i => ⟨(c i).2, hc i⟩, fun i => ⟨e.symm i, by simp⟩, hθe⟩
  · intro i
    refine ⟨?_, hδfΛ (e (Sum.inl i))⟩
    show ψ (b (e (Sum.inl i))) ∈ extendedFoliation K F
    rw [he_inl]
    show (∑ j, ((b (Fin.natAdd nJ i) j : K') : E) • η j) ∈ extendedFoliation K F
    refine Submodule.sum_mem _ (fun j _ => ?_)
    by_cases hj : (j : ℕ) < nJ
    · have : b (Fin.natAdd nJ i) j = 0 := htri _ _ (by rw [Fin.lt_def, Fin.coe_natAdd]; omega)
      rw [this]
      simp
    · obtain ⟨i', rfl⟩ : ∃ i' : Fin (Module.finrank K F), j = Fin.natAdd nJ i' :=
        ⟨⟨(j : ℕ) - nJ, by have := j.2; omega⟩, Fin.ext (by rw [Fin.coe_natAdd]; show (j : ℕ) = nJ + ((j : ℕ) - nJ); omega)⟩
      rw [hηnat]
      exact Submodule.smul_mem _ _ (hθFboth i').1
  · intro θ hθ
    obtain ⟨c, hc, hcrd, hθe⟩ := hspanE θ hθ.2
    obtain ⟨a, haK, hθa⟩ := (hθFiff θ).1 ⟨hθ.1, hθ.2.1⟩
    have hθW : (⟨θ, hθ.2.1⟩ : derivationsOfSubfield K') = ∑ i, (⟨a i, haK i⟩ : K') • vF i := by
      apply Subtype.ext
      simp [vF, Submodule.coe_sum, intermediateField_smul_eq, hθa]
    have hvan : ∀ j : Fin (nJ + Module.finrank K F), (j : ℕ) < nJ → ∑ i, c i * b i j = 0 := by
      intro j hj
      have hσj : σ j = Sum.inr (eJ.symm ⟨j, hj⟩) := hσcast ⟨j, hj⟩
      have h1 := congrFun hcrd j
      rw [sum_smul_apply] at h1
      rw [← h1]
      show B.repr _ (σ j) = 0
      rw [hθW, hσj]
      simp [← hBinl, Module.Basis.repr_self, Finsupp.single_apply]
    have hc0 := triangular_solution_eq_zero b htri hdiag c nJ hvan
    refine ⟨Module.finrank K F, fun i => (c (Fin.natAdd nJ i) : E), fun i => δf (Fin.natAdd nJ i),
      fun i => ⟨(c _).2, hc _⟩, fun i => ⟨i, by simp [he_inl]⟩, ?_⟩
    rw [hθe, Fin.sum_univ_add]
    have h0 : ∑ i : Fin nJ, ((c (Fin.castAdd (Module.finrank K F) i) : K') : E) •
        δf (Fin.castAdd (Module.finrank K F) i) = 0 :=
      Finset.sum_eq_zero (fun i _ => by rw [hc0 (Fin.castAdd _ i) (by simp)]; simp)
    rw [h0, zero_add]

end Foliation.AllRanks.Global.InvariantIdeals
