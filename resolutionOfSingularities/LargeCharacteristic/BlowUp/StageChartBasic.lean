import LargeCharacteristic.Stage.Basic
import LargeCharacteristic.BlowUp.Rees

universe u

noncomputable section

namespace LargeCharacteristic

open BlowUp

variable {R : Type u} [CommRing R] {r : ℕ}

theorem AffineStage.stageChart_tau_not_mem (st : AffineStage R r) (Z : Set (Ideal R))
    (hS4 : st.S4 Z) (q : Ideal st.algebra) [q.IsPrime]
    (hZq : q.comap (algebraMap R st.algebra) ∈ Z) (j : Fin r) : st.tauElem j ∉ q := by
  classical
  intro hj
  obtain ⟨a, ha, hax⟩ := SetLike.not_le_iff_exists.mp (hS4 _ hZq (-Pi.single j 1))
  apply hax
  have hmem : Laurent.monomial (-Pi.single j 1) a ∈ st.algebra := by
    intro m
    simp only [Laurent.monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with h
    · subst h
      exact ha
    · exact Ideal.zero_mem _
  have hprod : (⟨_, hmem⟩ : st.algebra) * st.tauElem j = algebraMap R st.algebra a := by
    apply Subtype.ext
    simp [AffineStage.tauElem, Laurent.tau, Laurent.monomial, AddMonoidAlgebra.coe_algebraMap]
  rw [Ideal.mem_comap, ← hprod]
  exact Ideal.mul_mem_left _ _ hj

variable [IsNoetherianRing R]

theorem stageChart_isNoetherianRing (J : Ideal R) (g : R) :
    IsNoetherianRing (blowUpChart J g) := by
  classical
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian J : J.FG)
  let x : Localization.Away g :=
    IsLocalization.mk' (Localization.Away g) (1 : R) (⟨g, Submonoid.mem_powers g⟩ : Submonoid.powers g)
  have hmk : ∀ a : R, IsLocalization.mk' (Localization.Away g) a
      (⟨g, Submonoid.mem_powers g⟩ : Submonoid.powers g) = a • x := fun a => by
    rw [IsLocalization.mk'_eq_mul_mk'_one, Algebra.smul_def]
  have hfg : (blowUpChart J g).FG := by
    refine ⟨s.image fun a => a • x, le_antisymm ?_ ?_⟩
    · rw [Algebra.adjoin_le_iff]
      intro y hy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_coe.mp hy |> Finset.mem_image.mp
      refine Algebra.subset_adjoin ⟨a, ?_, hmk a⟩
      rw [← hs]
      exact Ideal.subset_span ha
    · rw [blowUpChart, Algebra.adjoin_le_iff]
      rintro _ ⟨a, ha, rfl⟩
      show IsLocalization.mk' (Localization.Away g) a _ ∈ _
      rw [hmk a]
      rw [← hs] at ha
      refine Submodule.span_induction (p := fun a _ => a • x ∈
        Algebra.adjoin R ((s.image fun a => a • x : Finset _) : Set (Localization.Away g))) ?_ ?_ ?_ ?_ ha
      · intro b hb
        exact Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hb))
      · simp
      · intro b c _ _ hb hc
        rw [add_smul]
        exact add_mem hb hc
      · intro r b _ hb
        rw [smul_eq_mul, mul_smul]
        exact Subalgebra.smul_mem _ hb r
  have : Algebra.FiniteType R (blowUpChart J g) := (Subalgebra.fg_iff_finiteType _).mp hfg
  exact Algebra.FiniteType.isNoetherianRing R _

theorem AffineStage.stageChart_isNoetherianRing_algebra (st : AffineStage R r) (hS1 : st.S1) :
    IsNoetherianRing st.algebra := by
  have : Algebra.FiniteType R st.algebra := (Subalgebra.fg_iff_finiteType _).mp hS1
  exact Algebra.FiniteType.isNoetherianRing R _

theorem stageChart_spread_principal {A : Type*} [CommRing A] [IsNoetherianRing A] (P : Ideal A)
    [P.IsPrime] (I : Ideal A) (f : A)
    (hI : I.map (algebraMap A (Localization.AtPrime P)) =
      Ideal.span {algebraMap A (Localization.AtPrime P) f})
    (hf : algebraMap A (Localization.AtPrime P) f ∈ nonZeroDivisors (Localization.AtPrime P)) :
    ∃ s ∉ P, I.map (algebraMap A (Localization.Away s)) =
        Ideal.span {algebraMap A (Localization.Away s) f} ∧
      algebraMap A (Localization.Away s) f ∈ nonZeroDivisors (Localization.Away s) := by
  classical
  let L := Localization.AtPrime P
  let M := P.primeCompl

  obtain ⟨T, hT⟩ := (IsNoetherian.noetherian I : I.FG)
  have h1 : ∀ t ∈ T, ∃ m : M, ∃ a : A, (m : A) * t = a * f := by
    intro t ht
    have hmem : algebraMap A L t ∈ Ideal.span {algebraMap A L f} := by
      rw [← hI]
      exact Ideal.mem_map_of_mem _ (by rw [← hT]; exact Submodule.subset_span ht)
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hmem
    obtain ⟨⟨a, m⟩, rfl⟩ := IsLocalization.mk'_surjective M c
    have he : algebraMap A L (a * f) = algebraMap A L (m * t) := by
      rw [map_mul, map_mul, ← hc, ← mul_assoc, IsLocalization.mk'_spec']
    obtain ⟨w, hw⟩ := (IsLocalization.eq_iff_exists M L).mp he
    exact ⟨w * m, w * a, by simp only [Submonoid.coe_mul]; rw [mul_assoc, ← hw]; ring⟩

  have h2 : ∃ m : M, (m : A) * f ∈ I := by
    have hmem : algebraMap A L f ∈ I.map (algebraMap A L) := by
      rw [hI]
      exact Ideal.subset_span rfl
    obtain ⟨⟨i, m⟩, hm⟩ := (IsLocalization.mem_map_algebraMap_iff M L).mp hmem
    have he : algebraMap A L (f * m) = algebraMap A L i := by rw [map_mul]; exact hm
    obtain ⟨w, hw⟩ := (IsLocalization.eq_iff_exists M L).mp he
    refine ⟨w * m, ?_⟩
    have : ((w * m : M) : A) * f = w * i := by
      simp only [Submonoid.coe_mul]
      rw [← hw]
      ring
    rw [this]
    exact Ideal.mul_mem_left _ _ i.2

  let K : Ideal A := LinearMap.ker (LinearMap.mulRight A f)
  obtain ⟨B, hB⟩ := (IsNoetherian.noetherian K : K.FG)
  have h3 : ∀ b ∈ B, ∃ w : M, (w : A) * b = 0 := by
    intro b hb
    have hbK : b ∈ K := by rw [← hB]; exact Submodule.subset_span hb
    have hbf : b * f = 0 := hbK
    have : algebraMap A L b = 0 := by
      refine (mem_nonZeroDivisors_iff_right.mp hf) _ ?_
      rw [← map_mul, hbf, map_zero]
    exact (IsLocalization.map_eq_zero_iff M L b).mp this
  choose! mT aT hmT using h1
  choose! wB hwB using h3
  obtain ⟨mf, hmf⟩ := h2
  let s : A := (∏ t ∈ T, (mT t : A)) * mf * ∏ b ∈ B, (wB b : A)
  have hsM : s ∈ M := by
    refine mul_mem (mul_mem (prod_mem fun t _ => (mT t).2) mf.2) (prod_mem fun b _ => (wB b).2)
  have hunit : ∀ a : A, a ∣ s → IsUnit (algebraMap A (Localization.Away s) a) := fun a ha =>
    isUnit_of_dvd_unit (map_dvd _ ha) (IsLocalization.Away.algebraMap_isUnit s)
  refine ⟨s, hsM, ?_, ?_⟩
  · apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap, ← hT, Submodule.span_le]
      intro t ht
      rw [SetLike.mem_coe, Ideal.mem_comap]
      have hdvd : (mT t : A) ∣ s :=
        Dvd.dvd.mul_right (Dvd.dvd.mul_right (Finset.dvd_prod_of_mem _ ht) _) _
      obtain ⟨v, hv⟩ := (hunit _ hdvd).exists_left_inv
      rw [Ideal.mem_span_singleton']
      refine ⟨v * algebraMap A _ (aT t), ?_⟩
      rw [mul_assoc, ← map_mul, ← hmT t ht, map_mul, ← mul_assoc, hv, one_mul]
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      have hdvd : (mf : A) ∣ s := Dvd.dvd.mul_right (dvd_mul_left _ _) _
      obtain ⟨v, hv⟩ := (hunit _ hdvd).exists_left_inv
      have hfe : algebraMap A (Localization.Away s) f =
          v * algebraMap A (Localization.Away s) (mf * f) := by
        rw [map_mul, ← mul_assoc, hv, one_mul]
      rw [SetLike.mem_coe, hfe]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hmf)
  · rw [mem_nonZeroDivisors_iff_right]
    intro x hx
    obtain ⟨⟨y, n⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers s) x
    simp only at hx ⊢
    rw [mul_comm, IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_eq_zero_iff] at hx
    obtain ⟨m, hm⟩ := hx
    let W : A := ∏ b ∈ B, (wB b : A)
    have hWK : ∀ z ∈ K, W * z = 0 := by
      intro z hz
      rw [← hB] at hz
      refine Submodule.span_induction (p := fun z _ => W * z = 0) ?_ ?_ ?_ ?_ hz
      · intro b hb
        obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun b => (wB b : A)) hb
        rw [show W = (wB b : A) * c from hc, mul_comm (wB b : A), mul_assoc, hwB b hb, mul_zero]
      · exact mul_zero W
      · intro a b _ _ ha hb
        rw [mul_add, ha, hb, add_zero]
      · intro r a _ ha
        rw [smul_eq_mul, mul_left_comm, ha, mul_zero]
    have hmy : (m : A) * y ∈ K := by
      change (m : A) * y * f = 0
      rw [mul_assoc, mul_comm y, hm]
    have h0 : W * ((m : A) * y) = 0 := hWK _ hmy
    have hWu : IsUnit (algebraMap A (Localization.Away s) W) :=
      hunit W (dvd_mul_left _ _)
    have hmu : IsUnit (algebraMap A (Localization.Away s) (m : A)) := by
      obtain ⟨k, hk⟩ := m.2
      rw [← hk, map_pow]
      exact (IsLocalization.Away.algebraMap_isUnit s).pow k
    have hy : algebraMap A (Localization.Away s) y = 0 := by
      have := congrArg (algebraMap A (Localization.Away s)) h0
      rw [map_mul, map_mul, map_zero] at this
      exact hmu.mul_right_eq_zero.mp (hWu.mul_right_eq_zero.mp this)
    rw [IsLocalization.mk'_eq_mul_mk'_one, hy, zero_mul]

end LargeCharacteristic
