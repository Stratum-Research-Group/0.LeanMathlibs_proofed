import LargeCharacteristic.Foundations.PBasisFacts
import LargeCharacteristic.Foundations.DerivationCompletion
import LargeCharacteristic.PBasisExistence
import LargeCharacteristic.TaylorExistence

noncomputable section

namespace LargeCharacteristic

variable {p : ℕ}

theorem riTay_isPIndependent_of_forall_fin {R ι : Type*} [CommRing R] {b : ι → R}
    (h : ∀ (m : ℕ) (f : Fin m → ι), Function.Injective f → IsPIndependent p (b ∘ f)) :
    IsPIndependent p b := by
  classical
  intro a hr h0
  set I : Finset ι := a.support.biUnion fun μ => μ.support with hI
  let e : I ≃ Fin I.card := I.equivFin
  let f : Fin I.card → ι := fun x => (e.symm x : ι)
  have hf : Function.Injective f := fun x y hxy => e.symm.injective (Subtype.ext hxy)
  refine PBasis.eq_zero_of_comp hf (h _ f hf) a (fun μ hμ i hi => ?_) hr h0
  refine ⟨e ⟨i, Finset.mem_biUnion.2 ⟨μ, hμ, hi⟩⟩, ?_⟩
  simp [f]

theorem riTay_injective_of_isPIndependent [Fact p.Prime] {R ι : Type*} [CommRing R]
    [Nontrivial R] [CharP R p] {b : ι → R} (hb : IsPIndependent p b) : Function.Injective b := by
  classical
  have hp := (Fact.out : p.Prime)
  intro i i' h
  by_contra hne
  have hμ : (Finsupp.single i 1 : ι →₀ ℕ) ≠ Finsupp.single i' 1 := by
    intro h'
    exact hne (Finsupp.single_left_injective one_ne_zero h')
  let a : (ι →₀ ℕ) →₀ R :=
    Finsupp.single (Finsupp.single i 1) 1 + Finsupp.single (Finsupp.single i' 1) (-1)
  have ha : a ≠ 0 := by
    intro h0
    have := congrArg (fun a : (ι →₀ ℕ) →₀ R => a (Finsupp.single i 1)) h0
    simp [a, hμ.symm] at this
  apply ha
  refine hb a (fun μ hμ' => ?_) ?_
  · have hsub := Finsupp.support_add hμ'
    rcases Finset.mem_union.1 hsub with h1 | h1
    · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset h1)]
      intro x
      simp only [Finsupp.single_apply]
      have := hp.two_le
      split_ifs <;> omega
    · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset h1)]
      intro x
      simp only [Finsupp.single_apply]
      have := hp.two_le
      split_ifs <;> omega
  · unfold PBasis.combination
    rw [Finsupp.sum_add_index' (fun _ => by simp [hp.ne_zero]) (fun _ c c' => by
      rw [add_pow_char, add_mul]), Finsupp.sum_single_index (by simp [hp.ne_zero]),
      Finsupp.sum_single_index (by simp [hp.ne_zero])]
    simp [PBasis.monomial, neg_one_pow_char, h]

theorem riTay_isPSeparable_of_isPBasis [Fact p.Prime] {k k' ι : Type*} [Field k] [Field k']
    [CharP k p] [CharP k' p] {b : ι → k} (hb : IsPBasis p b) (J : k →+* k')
    (hJ : IsPIndependent p (J ∘ b)) : IsPSeparable p J := by
  classical
  have hinj : Function.Injective b := riTay_injective_of_isPIndependent hb.isPIndependent
  let e : ι ≃ Set.range b := Equiv.ofInjective b hinj
  have hval : (Subtype.val : Set.range b → k) ∘ e = b := by
    funext i
    simp [e]
  rw [isPSeparable_iff_exists_isPBasis]
  refine ⟨Set.range b, ⟨?_, ?_⟩, ?_⟩
  · exact IsPIndependent.comp_equiv e (by rw [hval]; exact hb.isPIndependent)
  · intro x
    obtain ⟨a, hr, rfl⟩ := hb.isPGenerating x
    refine ⟨a.mapDomain (Finsupp.mapDomain e), fun μ hμ => ?_, ?_⟩
    · obtain ⟨ν, hν, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hμ)
      intro y
      obtain ⟨i, rfl⟩ := e.surjective y
      rw [Finsupp.mapDomain_apply_of_injective e.injective]
      exact hr ν hν i
    · rw [PBasis.combination_mapDomain e.injective, hval]
  · have h2 : (fun x : Set.range b => J x) ∘ e = J ∘ b := by
      funext i
      simp [e]
    exact IsPIndependent.comp_equiv e (by rw [h2]; exact hJ)

section CoeffDerivation

variable {σ K : Type*} [CommRing K]

def riTayCoeffAddHom (D : Derivation ℤ K K) : MvPowerSeries σ K →+ MvPowerSeries σ K where
  toFun g := fun m => D (MvPowerSeries.coeff m g)
  map_zero' := by
    funext m
    show D (MvPowerSeries.coeff m 0) = 0
    simp
  map_add' f g := by
    funext m
    simp only [map_add]
    rfl

theorem riTayCoeffAddHom_coeff (D : Derivation ℤ K K) (g : MvPowerSeries σ K) (m : σ →₀ ℕ) :
    MvPowerSeries.coeff m (riTayCoeffAddHom D g) = D (MvPowerSeries.coeff m g) := rfl

def riTayCoeffDerivation (D : Derivation ℤ K K) :
    Derivation ℤ (MvPowerSeries σ K) (MvPowerSeries σ K) :=
  Derivation.mk' (riTayCoeffAddHom D).toIntLinearMap fun f g => by
    classical
    ext m
    change D (MvPowerSeries.coeff m (f * g)) =
      MvPowerSeries.coeff m (f * riTayCoeffAddHom D g + g * riTayCoeffAddHom D f)
    rw [mul_comm g, map_add, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul, map_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Derivation.leibniz, riTayCoeffAddHom_coeff, riTayCoeffAddHom_coeff, smul_eq_mul, smul_eq_mul]
    ring

theorem riTayCoeffDerivation_coeff (D : Derivation ℤ K K) (g : MvPowerSeries σ K) (m : σ →₀ ℕ) :
    MvPowerSeries.coeff m (riTayCoeffDerivation D g) = D (MvPowerSeries.coeff m g) := rfl

theorem riTayCoeffDerivation_C (D : Derivation ℤ K K) (a : K) :
    riTayCoeffDerivation (σ := σ) D (MvPowerSeries.C a) = MvPowerSeries.C (D a) := by
  classical
  ext m
  rw [riTayCoeffDerivation_coeff, MvPowerSeries.coeff_C, MvPowerSeries.coeff_C]
  split_ifs <;> simp

theorem riTayCoeffDerivation_X (D : Derivation ℤ K K) (v : σ) :
    riTayCoeffDerivation D (MvPowerSeries.X v : MvPowerSeries σ K) = 0 := by
  classical
  ext m
  rw [riTayCoeffDerivation_coeff, MvPowerSeries.coeff_X]
  split_ifs <;> simp

end CoeffDerivation

def riTayIntDerivation {A : Type*} [CommRing A] (d : A → A) (hadd : ∀ x y, d (x + y) = d x + d y)
    (hl : ∀ x y, d (x * y) = x * d y + y * d x) : Derivation ℤ A A :=
  Derivation.mk' (AddMonoidHom.mk' d hadd).toIntLinearMap fun x y => by
    simp [smul_eq_mul, hl]

theorem riTayIntDerivation_apply {A : Type*} [CommRing A] (d : A → A)
    (hadd : ∀ x y, d (x + y) = d x + d y) (hl : ∀ x y, d (x * y) = x * d y + y * d x) (x : A) :
    riTayIntDerivation d hadd hl x = d x := rfl

theorem riTay_isPSeparable_taylor [Fact p.Prime] {k K β ϑ : Type*} [Field k] [Field K] [CharP k p]
    [CharP K p] {b : β → k} (hb : IsPBasis p b) {s : Set β} (j : k →+* K)
    (hj : IsPIndependent p (fun i : {i // i ∉ s} => j (b i)))
    [Finite ϑ] {u : s → ϑ} (hu : Function.Injective u)
    {T : k →+* MvPowerSeries ϑ k} (hT : IsTaylorMap b s u T) :
    IsPSeparable p ((algebraMap (MvPowerSeries ϑ K) (FractionRing (MvPowerSeries ϑ K))).comp
      ((MvPowerSeries.map j).comp T)) := by
  classical
  have hCinj : Function.Injective (MvPowerSeries.C : K →+* MvPowerSeries ϑ K) := fun x y h => by
    simpa using congrArg MvPowerSeries.constantCoeff h
  have : CharP (MvPowerSeries ϑ K) p := charP_of_injective_ringHom hCinj p
  have : CharP (FractionRing (MvPowerSeries ϑ K)) p :=
    charP_of_injective_algebraMap (IsFractionRing.injective (MvPowerSeries ϑ K) (FractionRing (MvPowerSeries ϑ K))) p
  set J := (algebraMap (MvPowerSeries ϑ K) (FractionRing (MvPowerSeries ϑ K))).comp
      ((MvPowerSeries.map j).comp T) with hJ
  have hJs : ∀ i (hi : i ∈ s), J (b i) = algebraMap (MvPowerSeries ϑ K) (FractionRing (MvPowerSeries ϑ K))
      (MvPowerSeries.C (j (b i)) + MvPowerSeries.X (u ⟨i, hi⟩)) := by
    intro i hi
    simp [hJ, hT.apply_of_mem i hi, MvPowerSeries.map_C, MvPowerSeries.map_X]
  have hJn : ∀ i, i ∉ s → J (b i) = algebraMap (MvPowerSeries ϑ K) (FractionRing (MvPowerSeries ϑ K))
      (MvPowerSeries.C (j (b i))) := by
    intro i hi
    simp [hJ, hT.apply_of_not_mem i hi, MvPowerSeries.map_C]
  choose ext hextspec using derivationCompletion_exists_localization
    (R := MvPowerSeries ϑ K) (nonZeroDivisors (MvPowerSeries ϑ K)) (FractionRing (MvPowerSeries ϑ K))
  let dX := fun v : ϑ =>
    riTayIntDerivation (fun x => MvPowerSeries.pderiv (R := K) v x) (fun x y => map_add _ x y)
      (fun x y => by rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul])
  let dC := fun D : Derivation ℤ K K =>
    riTayIntDerivation (fun x => riTayCoeffDerivation (σ := ϑ) D x) (fun x y => map_add _ x y)
      (fun x y => by rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul])
  have hinj := riTay_injective_of_isPIndependent hj
  have hindep : IsPIndependent p
      (Subtype.val : Set.range (fun i : {i // i ∉ s} => j (b i)) → K) :=
    IsPIndependent.comp_equiv (Equiv.ofInjective _ hinj) (by
      have : (Subtype.val : Set.range (fun i : {i // i ∉ s} => j (b i)) → K) ∘
          (Equiv.ofInjective _ hinj) = fun i : {i // i ∉ s} => j (b i) := by
        funext i
        simp
      rw [this]
      exact hj)
  obtain ⟨B'', hB''sub, hB''⟩ := PBasis.exists_isPBasis_superset hindep
  choose Dd hDd using fun x : B'' => derivationCompletion_exists_dual hB'' x
  have hmem : ∀ i : {i // i ∉ s}, j (b i) ∈ B'' := fun i => hB''sub ⟨i, rfl⟩
  let Dn : {i // i ∉ s} → Derivation ℤ K K := fun i => Dd ⟨j (b i), hmem i⟩
  have hDn : ∀ i i' : {i // i ∉ s}, Dn i (j (b i')) = if i' = i then 1 else 0 := by
    intro i i'
    have h1 := hDd ⟨j (b i), hmem i⟩ ⟨j (b i'), hmem i'⟩
    simp only at h1
    simp only [Dn]
    rw [h1]
    by_cases h : i' = i
    · subst h
      simp
    · rw [if_neg h, if_neg]
      intro h'
      exact h (hinj (congrArg Subtype.val h'))
  apply riTay_isPSeparable_of_isPBasis hb J
  apply riTay_isPIndependent_of_forall_fin
  intro m f hf
  let Dfam := fun r : Fin m =>
    if h : f r ∈ s then ext (dX (u ⟨f r, h⟩)) else ext (dC (Dn ⟨f r, h⟩))
  have hentry : ∀ r c, ¬ (f r ∉ s ∧ f c ∈ s) →
      Dfam r (J (b (f c))) = if r = c then 1 else 0 := by
    intro r c hrc
    by_cases hr : f r ∈ s
    · by_cases hc : f c ∈ s
      · simp only [Dfam, dif_pos hr, hJs _ hc, hextspec, dX, riTayIntDerivation_apply, map_add,
          MvPowerSeries.pderiv_C]
        by_cases h : r = c
        · subst h
          simp [MvPowerSeries.pderiv_X_self]
        · have hne : u ⟨f c, hc⟩ ≠ u ⟨f r, hr⟩ := fun h' =>
            h (hf (congrArg Subtype.val (hu h'))).symm
          simp [MvPowerSeries.pderiv_X_of_ne hne, h]
      · have h : r ≠ c := fun h => hc (h ▸ hr)
        simp [Dfam, dif_pos hr, hJn _ hc, hextspec, dX, riTayIntDerivation_apply, h]
    · have hc : f c ∉ s := fun hc => hrc ⟨hr, hc⟩
      simp only [Dfam, dif_neg hr, hJn _ hc, hextspec, dC, riTayIntDerivation_apply,
        riTayCoeffDerivation_C]
      rw [show j (b (f c)) = j (b ((⟨f c, hc⟩ : {i // i ∉ s}) : β)) from rfl, hDn]
      by_cases h : r = c
      · subst h
        simp
      · have h' : (⟨f c, hc⟩ : {i // i ∉ s}) ≠ ⟨f r, hr⟩ := fun h' =>
          h (hf (congrArg Subtype.val h')).symm
        rw [if_neg h', if_neg h]
        simp
  set M : Matrix (Fin m) (Fin m) (FractionRing (MvPowerSeries ϑ K)) :=
    Matrix.of fun r c => Dfam r ((J ∘ b ∘ f) c) with hM
  set Nm : Matrix (Fin m) (Fin m) (FractionRing (MvPowerSeries ϑ K)) :=
    Matrix.of fun r c => if f r ∉ s ∧ f c ∈ s then M r c else 0 with hNm
  have hMN : M = 1 + Nm := by
    ext r c
    simp only [Matrix.add_apply, Matrix.one_apply, hNm, Matrix.of_apply]
    by_cases h : f r ∉ s ∧ f c ∈ s
    · rw [if_pos h]
      have : r ≠ c := fun e => h.1 (e ▸ h.2)
      simp [this]
    · rw [if_neg h, add_zero, hM, Matrix.of_apply, Function.comp_apply, Function.comp_apply,
        hentry r c h]
  have hNN : Nm * Nm = 0 := by
    ext r c
    simp only [Matrix.mul_apply, hNm, Matrix.of_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases h1 : f x ∈ s
    · rw [if_neg (fun h2 : f x ∉ s ∧ f c ∈ s => h2.1 h1), mul_zero]
    · rw [if_neg (fun h2 : f r ∉ s ∧ f x ∈ s => h1 h2.2), zero_mul]
  have hunit : IsUnit M.det := by
    apply Matrix.isUnit_det_of_right_inverse (B := 1 - Nm)
    rw [hMN, add_mul, one_mul, mul_sub, mul_one, hNN, sub_zero, sub_add_cancel]
  exact PBasis.isPIndependent_of_isUnit_det (J ∘ b ∘ f) Dfam hunit

end LargeCharacteristic

end
