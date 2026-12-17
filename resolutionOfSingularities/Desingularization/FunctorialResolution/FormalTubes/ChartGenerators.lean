import Desingularization.FunctorialResolution.FormalTubes.EtaleCoordinateChart.FamilyData
universe u

namespace Desingularization.FunctorialResolution.FormalTubes

section
variable {S : Type u} [CommRing S]

lemma generator_mem_blowupChart (J : Ideal S) {j a : S} (ha : a ∈ J) :
    algebraMap S (Localization.Away j) a * IsLocalization.Away.invSelf j ∈ blowupChart J j :=
  Algebra.subset_adjoin ⟨a, ha, rfl⟩

def saturation {W : Type*} [CommRing W] [Algebra S W] (B : Subalgebra S W) (v : W) (hv : v ∈ B) :
    Subalgebra S W where
  carrier := {z | ∃ m : ℕ, z * v ^ m ∈ B}
  mul_mem' := by
    rintro x y ⟨m, hm⟩ ⟨n, hn⟩
    refine ⟨m + n, ?_⟩
    have : x * y * v ^ (m + n) = (x * v ^ m) * (y * v ^ n) := by ring
    rw [this]; exact B.mul_mem hm hn
  add_mem' := by
    rintro x y ⟨m, hm⟩ ⟨n, hn⟩
    refine ⟨m + n, ?_⟩
    have : (x + y) * v ^ (m + n) = (x * v ^ m) * v ^ n + (y * v ^ n) * v ^ m := by ring
    rw [this]
    exact B.add_mem (B.mul_mem hm (B.pow_mem hv n)) (B.mul_mem hn (B.pow_mem hv m))
  algebraMap_mem' r := ⟨0, by rw [pow_zero, mul_one]; exact B.algebraMap_mem r⟩

section
variable (J : Ideal S) (j : S) (W : Type u) [CommRing W] [Algebra S W] [Algebra (Localization.Away j) W]
  [IsScalarTower S (Localization.Away j) W]

noncomputable def chartToTarget : blowupChart J j →ₐ[S] W :=
  (IsScalarTower.toAlgHom S (Localization.Away j) W).comp (blowupChart J j).val

noncomputable def inverseInTarget : W := algebraMap (Localization.Away j) W (IsLocalization.Away.invSelf j)

lemma algebraMap_mul_inverseInTarget : algebraMap S W j * inverseInTarget j W = 1 := by
  rw [inverseInTarget, IsScalarTower.algebraMap_apply S (Localization.Away j) W, ← map_mul,
    IsLocalization.Away.mul_invSelf, map_one]

lemma chartToTarget_generator {a : S} (ha : a ∈ J) :
    chartToTarget J j W ⟨_, generator_mem_blowupChart J ha⟩ = algebraMap S W a * inverseInTarget j W := by
  simp [chartToTarget, inverseInTarget, IsScalarTower.algebraMap_apply S (Localization.Away j) W]

lemma chartToTarget_eq (g : S) [IsLocalization.Away (algebraMap S (Localization.Away j) g) W] (hg : g ∈ J)
    (x y : blowupChart J j) (h : chartToTarget J j W x = chartToTarget J j W y) :
    ∃ n : ℕ, (⟨_, generator_mem_blowupChart J hg⟩ : blowupChart J j) ^ n * x =
      (⟨_, generator_mem_blowupChart J hg⟩ : blowupChart J j) ^ n * y := by
  have h' : algebraMap (Localization.Away j) W x = algebraMap (Localization.Away j) W y := h
  obtain ⟨⟨_, n, rfl⟩, hn⟩ :=
    IsLocalization.exists_of_eq (M := Submonoid.powers (algebraMap S (Localization.Away j) g)) h'
  refine ⟨n, Subtype.ext ?_⟩
  simp only at hn
  simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, mul_pow]
  linear_combination (IsLocalization.Away.invSelf j ^ n) * hn

lemma chartToTarget_range_le_saturation (B : Subalgebra S W) (v : W) (hv : v ∈ B)
    (h : ∀ a ∈ J, algebraMap S W a * inverseInTarget j W * v ∈ B) : (chartToTarget J j W).range ≤ saturation B v hv := by
  rw [chartToTarget, AlgHom.range_comp, Subalgebra.range_val, blowupChart, Subalgebra.map_le, Algebra.adjoin_le_iff]
  rintro _ ⟨a, ha, rfl⟩
  refine ⟨1, ?_⟩
  have := h a ha
  simpa [inverseInTarget, IsScalarTower.algebraMap_apply S (Localization.Away j) W] using this

end

section
variable (J : Ideal S) (j g : S) (W : Type u) [CommRing W] [Algebra S W]
  [Algebra (Localization.Away j) W] [IsScalarTower S (Localization.Away j) W]
  [Algebra (Localization.Away g) W] [IsScalarTower S (Localization.Away g) W]

lemma chartToTarget_cross (a : S) :
    algebraMap S W a * inverseInTarget j W * (algebraMap S W j * inverseInTarget g W) = algebraMap S W a * inverseInTarget g W := by
  linear_combination (algebraMap S W a * inverseInTarget g W) * algebraMap_mul_inverseInTarget j W

lemma isLocalization_side [IsLocalization.Away (algebraMap S (Localization.Away j) g) W] (hj : j ∈ J) (hg : g ∈ J)
    (A : Subalgebra S W) (h1 : (chartToTarget J j W).range ≤ A) (h2 : (chartToTarget J g W).range ≤ A)
    (h3 : A ≤ (chartToTarget J j W).range ⊔ (chartToTarget J g W).range) :
    letI : Algebra (blowupChart J j) A :=
      ((chartToTarget J j W).codRestrict A (fun x => h1 ⟨x, rfl⟩)).toRingHom.toAlgebra
    IsLocalization.Away (⟨_, generator_mem_blowupChart J hg⟩ : blowupChart J j) A := by
  letI : Algebra (blowupChart J j) A :=
    ((chartToTarget J j W).codRestrict A (fun x => h1 ⟨x, rfl⟩)).toRingHom.toAlgebra
  have hval : ∀ x : blowupChart J j, ((algebraMap (blowupChart J j) A x : A) : W) = chartToTarget J j W x := fun _ => rfl
  have hu : chartToTarget J j W ⟨_, generator_mem_blowupChart J hg⟩ = algebraMap S W g * inverseInTarget j W := chartToTarget_generator J j W hg
  have hv : chartToTarget J g W ⟨_, generator_mem_blowupChart J hj⟩ = algebraMap S W j * inverseInTarget g W := chartToTarget_generator J g W hj
  have huv : algebraMap S W g * inverseInTarget j W * (algebraMap S W j * inverseInTarget g W) = 1 := by
    rw [chartToTarget_cross j g W g, algebraMap_mul_inverseInTarget]
  apply IsLocalization.Away.mk
  · refine IsUnit.of_mul_eq_one ⟨_, h2 ⟨⟨_, generator_mem_blowupChart J hj⟩, rfl⟩⟩ (Subtype.ext ?_)
    have hv' : (chartToTarget J g W).toRingHom ⟨_, generator_mem_blowupChart J hj⟩ = _ := hv
    simp only [Subalgebra.coe_mul, hval, hu, Subalgebra.coe_one]
    rw [hv', huv]
  · intro s
    have hsat : (chartToTarget J j W).range ⊔ (chartToTarget J g W).range ≤
        saturation (chartToTarget J j W).range (chartToTarget J j W ⟨_, generator_mem_blowupChart J hg⟩) ⟨_, rfl⟩ := by
      refine sup_le (fun z hz => ⟨0, by rwa [pow_zero, mul_one]⟩) ?_
      refine chartToTarget_range_le_saturation J g W _ _ _ (fun a ha => ?_)
      rw [hu, chartToTarget_cross g j W a]
      exact ⟨_, chartToTarget_generator J j W ha⟩
    obtain ⟨m, x, hx⟩ := hsat (h3 s.2)
    refine ⟨m, x, Subtype.ext ?_⟩
    simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, hval]
    exact hx.symm
  · intro a b hab
    exact chartToTarget_eq J j W g hg a b (congrArg Subtype.val hab)

end

theorem atPrime_equiv_of_away {R1 R2 A : Type*} [CommRing R1] [CommRing R2] [CommRing A] [Algebra R1 A]
    [Algebra R2 A] (u : R1) (v : R2) [IsLocalization.Away u A] [IsLocalization.Away v A] (P : Ideal A)
    [P.IsPrime] (Q1 : Ideal R1) (Q2 : Ideal R2) [Q1.IsPrime] [Q2.IsPrime]
    (h1 : P.comap (algebraMap R1 A) = Q1) (h2 : P.comap (algebraMap R2 A) = Q2) :
    Nonempty (Localization.AtPrime Q1 ≃+* Localization.AtPrime Q2) := by
  subst h1 h2
  have e1 := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization (Submonoid.powers u)
    (Localization.AtPrime P) P
  have e2 := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization (Submonoid.powers v)
    (Localization.AtPrime P) P
  exact ⟨(IsLocalization.algEquiv (P.comap (algebraMap R1 A)).primeCompl _
      (Localization.AtPrime P)).toRingEquiv.trans
    (IsLocalization.algEquiv (P.comap (algebraMap R2 A)).primeCompl _ (Localization.AtPrime P)).toRingEquiv.symm⟩

theorem exists_prime_chart_local_iso (J : Ideal S) {j g : S} (hj : j ∈ J) (hg : g ∈ J) (Q : Ideal (blowupChart J j))
    [Q.IsPrime] (hQ : (⟨_, generator_mem_blowupChart J hg⟩ : blowupChart J j) ∉ Q) :
    ∃ (Q2 : Ideal (blowupChart J g)) (_ : Q2.IsPrime),
      (∀ s : S, algebraMap S _ s ∈ Q → algebraMap S _ s ∈ Q2) ∧
      Nonempty (Localization.AtPrime Q ≃+* Localization.AtPrime Q2) := by
  let W := Localization.Away (algebraMap S (Localization.Away j) g)
  have hgu : IsUnit (algebraMap S W g) := by
    rw [IsScalarTower.algebraMap_apply S (Localization.Away j) W]
    exact IsLocalization.Away.algebraMap_isUnit _
  letI : Algebra (Localization.Away g) W := (IsLocalization.Away.lift g hgu).toAlgebra
  haveI : IsScalarTower S (Localization.Away g) W := IsScalarTower.of_algebraMap_eq (fun x =>
    (IsLocalization.Away.lift_eq g hgu x).symm)
  haveI : IsLocalization.Away (algebraMap S (Localization.Away g) j) W :=
    IsLocalization.Away.commutes (Localization.Away g) (Localization.Away j) W g j
  let A := (chartToTarget J j W).range ⊔ (chartToTarget J g W).range
  letI i1 : Algebra (blowupChart J j) A :=
    ((chartToTarget J j W).codRestrict A (fun x => le_sup_left (a := (chartToTarget J j W).range) ⟨x, rfl⟩)).toRingHom.toAlgebra
  letI i2 : Algebra (blowupChart J g) A :=
    ((chartToTarget J g W).codRestrict A (fun x => le_sup_right (a := (chartToTarget J j W).range) ⟨x, rfl⟩)).toRingHom.toAlgebra
  have l1 := isLocalization_side J j g W hj hg A le_sup_left le_sup_right le_rfl
  have l2 := isLocalization_side J g j W hg hj A le_sup_right le_sup_left (le_of_eq (sup_comm _ _))
  have disj : Disjoint (Submonoid.powers (⟨_, generator_mem_blowupChart J hg⟩ : blowupChart J j) : Set (blowupChart J j)) Q :=
    (Ideal.disjoint_powers_iff_notMem_of_isPrime _).mpr hQ
  let P := Q.map (algebraMap (blowupChart J j) A)
  haveI hP : P.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint _ A Q ‹_› disj
  have hPQ : P.comap (algebraMap (blowupChart J j) A) = Q :=
    IsLocalization.under_map_of_isPrime_disjoint _ A ‹_› disj
  have hS : ∀ s : S, algebraMap (blowupChart J g) A (algebraMap S _ s) =
      algebraMap (blowupChart J j) A (algebraMap S _ s) := fun s => by
    apply Subtype.ext
    change chartToTarget J g W _ = chartToTarget J j W _
    rw [AlgHom.commutes, AlgHom.commutes]
  refine ⟨P.comap (algebraMap (blowupChart J g) A), inferInstance, fun s hs => ?_, ?_⟩
  · rw [Ideal.mem_comap, hS]; exact Ideal.mem_map_of_mem _ hs
  · exact atPrime_equiv_of_away (⟨_, generator_mem_blowupChart J hg⟩ : blowupChart J j)
      (⟨_, generator_mem_blowupChart J hj⟩ : blowupChart J g) P Q _ hPQ rfl

theorem regularOver_of_span (J : Ideal S) (t : S) (G : Set S) (hG : Ideal.span G = J)
    (h : ∀ g ∈ G, ∀ Q : PrimeSpectrum (blowupChart J g), algebraMap S _ t ∈ Q.asIdeal →
      IsRegularLocalRing (Localization.AtPrime Q.asIdeal)) : RegularOverParameter J t := by
  intro j hj Q htQ
  have hGJ : ∀ x ∈ Ideal.span G, x ∈ J := fun x hx => hG ▸ hx
  obtain ⟨g, hgG, hgQ⟩ : ∃ g, ∃ hgG : g ∈ G,
      (⟨_, generator_mem_blowupChart J (hGJ g (Ideal.subset_span hgG))⟩ : blowupChart J j) ∉ Q.asIdeal := by
    by_contra hcon
    push Not at hcon
    have key : ∀ a (ha : a ∈ Ideal.span G),
        (⟨_, generator_mem_blowupChart J (hGJ a ha)⟩ : blowupChart J j) ∈ Q.asIdeal := by
      intro a ha
      induction ha using Submodule.span_induction with
      | mem x hx => exact hcon x hx
      | zero => convert Q.asIdeal.zero_mem; simp
      | add x y hx hy ihx ihy =>
        convert Q.asIdeal.add_mem ihx ihy; simp [add_mul]
      | smul r x hx ihx =>
        convert Q.asIdeal.mul_mem_left (algebraMap S (blowupChart J j) r) ihx
        simp [mul_assoc, Algebra.smul_def]
    have h1 := key j (hG ▸ hj)
    apply Q.2.ne_top
    rw [Ideal.eq_top_iff_one]
    convert h1; simp [IsLocalization.Away.mul_invSelf]
  obtain ⟨Q2, hQ2, hs, ⟨e⟩⟩ := exists_prime_chart_local_iso J hj (hGJ g (Ideal.subset_span hgG)) Q.asIdeal hgQ
  have := h g hgG ⟨Q2, hQ2⟩ (hs t htQ)
  exact IsRegularLocalRing.of_ringEquiv e.symm

end

end Desingularization.FunctorialResolution.FormalTubes
