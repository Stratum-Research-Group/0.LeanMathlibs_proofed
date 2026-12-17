import Desingularization.FunctorialResolution.CotangentIndependence.CotangentClasses
import Desingularization.FunctorialResolution.RegularityUnderFlatMaps.ClosedFiberCriterion
import Desingularization.PrimeSpanHeight.SpanOfRegularParameters
import Desingularization.RegularLocalRing.RegularLocalRingIsDomain
namespace Desingularization.FunctorialResolution.FlatRegularParameters.RegularSystems
open IsLocalRing

universe u

section

section

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] [IsLocalRing A] [IsLocalRing B]
  [IsLocalHom (algebraMap A B)]

theorem _root_.Desingularization.FunctorialResolution.FlatRegularParameters.exists_regular_system_of_flat_regular_fiber [IsNoetherianRing A] [IsNoetherianRing B] [Module.Flat A B]
    (hF : IsRegularLocalRing (B ⧸ (maximalIdeal A).map (algebraMap A B))) {m : ℕ} (z : Fin m → A)
    (hz : Ideal.span (Set.range z) = maximalIdeal A) (hdimA : ringKrullDim A = m) :
    ∃ (r : ℕ) (t : Fin r → B),
      Ideal.span (Set.range (Fin.append (fun i => algebraMap A B (z i)) t)) = maximalIdeal B ∧
      ringKrullDim B = ((m + r : ℕ) : WithBot ℕ∞) := by
  classical
  have : Module.FaithfullyFlat A B := Module.FaithfullyFlat.of_flat_of_isLocalHom
  set I : Ideal B := (maximalIdeal A).map (algebraMap A B) with hI
  have hover : maximalIdeal A = Ideal.comap (algebraMap A B) (maximalIdeal B) :=
    Ideal.LiesOver.over (P := maximalIdeal B) (p := maximalIdeal A)
  have hIn : I ≤ maximalIdeal B := by
    rw [hI, Ideal.map_le_iff_le_comap, ← hover]
  have hFdom : IsDomain (B ⧸ I) := _root_.Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.isDomain _
  have hIp : I.IsPrime := (Ideal.Quotient.isDomain_iff_prime I).1 hFdom
  have hmapn : (maximalIdeal B).map (Ideal.Quotient.mk I) = maximalIdeal (B ⧸ I) := by
    have hc : (maximalIdeal (B ⧸ I)).comap (Ideal.Quotient.mk I) = maximalIdeal B :=
      IsLocalRing.eq_maximalIdeal
        (Ideal.comap_isMaximal_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective)
    rw [← hc, Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective]
  have hdim := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (maximalIdeal A) (maximalIdeal B)
  rw [← hI, hmapn] at hdim
  have hFeq : ((maximalIdeal (B ⧸ I)).spanFinrank : ℕ∞) = (maximalIdeal (B ⧸ I)).height :=
    le_antisymm ((_root_.Desingularization.FunctorialResolution.RegularityUnderFlatMaps.isRegularLocalRing_iff_spanFinrank_le_height _).1 hF) (Ideal.height_le_spanFinrank _ Ideal.IsPrime.ne_top')
  have hfgF : (maximalIdeal (B ⧸ I)).FG := (maximalIdeal (B ⧸ I)).fg_of_isNoetherianRing
  set GF : Finset (B ⧸ I) := (Submodule.FG.finite_generators hfgF).toFinset with hGF
  have hGFspan : Ideal.span (GF : Set (B ⧸ I)) = maximalIdeal (B ⧸ I) := by
    rw [hGF, Set.Finite.coe_toFinset]; exact (maximalIdeal (B ⧸ I)).span_generators
  have hGFcard : GF.card = (maximalIdeal (B ⧸ I)).spanFinrank := by
    rw [← Submodule.FG.generators_ncard hfgF, Set.ncard_eq_toFinset_card _ (Submodule.FG.finite_generators hfgF)]
  set r := GF.card with hr
  let eF : GF ≃ Fin r := GF.equivFin
  let tb : Fin r → B ⧸ I := fun i => (eF.symm i).1
  let t : Fin r → B := fun i => (Ideal.Quotient.mk_surjective (tb i)).choose
  have ht : ∀ i, Ideal.Quotient.mk I (t i) = tb i := fun i => (Ideal.Quotient.mk_surjective (tb i)).choose_spec
  have htb : Set.range tb = (GF : Set (B ⧸ I)) := by
    ext y; constructor
    · rintro ⟨i, rfl⟩; exact (eF.symm i).2
    · intro hy; exact ⟨eF ⟨y, hy⟩, by simp [tb]⟩
  refine ⟨r, t, ?_, ?_⟩
  · apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · rw [Fin.append_left]
        have hzj : z j ∈ maximalIdeal A := hz ▸ Ideal.subset_span ⟨j, rfl⟩
        rw [hover] at hzj
        exact hzj
      · rw [Fin.append_right]
        by_contra hx
        have hu : IsUnit (t j) := (IsLocalRing.notMem_maximalIdeal).mp hx
        have hxF : tb j ∈ maximalIdeal (B ⧸ I) := by
          rw [← hGFspan, ← htb]; exact Ideal.subset_span ⟨j, rfl⟩
        rw [← ht] at hxF
        exact (mem_maximalIdeal _).mp hxF (hu.map _)
    · intro x hx
      have h1 : Ideal.Quotient.mk I x ∈ Ideal.map (Ideal.Quotient.mk I) (Ideal.span (Set.range t)) := by
        have e1 : Ideal.map (Ideal.Quotient.mk I) (Ideal.span (Set.range t)) = maximalIdeal (B ⧸ I) := by
          rw [Ideal.map_span, ← Set.range_comp, show (Ideal.Quotient.mk I ∘ t) = tb from funext ht, htb, hGFspan]
        rw [e1, ← hmapn]
        exact Ideal.mem_map_of_mem _ hx
      have h2 := Ideal.mem_comap.mpr h1
      rw [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker] at h2
      have hIs : I = Ideal.span (Set.range fun i => algebraMap A B (z i)) := by
        rw [hI, ← hz, Ideal.map_span, ← Set.range_comp]; rfl
      have hle1 : Ideal.span (Set.range t) ≤
          Ideal.span (Set.range (Fin.append (fun i => algebraMap A B (z i)) t)) := by
        apply Ideal.span_mono
        rintro _ ⟨j, rfl⟩
        exact ⟨Fin.natAdd m j, Fin.append_right _ _ _⟩
      have hle2 : I ≤ Ideal.span (Set.range (Fin.append (fun i => algebraMap A B (z i)) t)) := by
        rw [hIs]
        apply Ideal.span_mono
        rintro _ ⟨j, rfl⟩
        exact ⟨Fin.castAdd r j, Fin.append_left _ _ _⟩
      exact (sup_le hle1 hle2) h2
  · rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim, hdim, ← hFeq, ← hGFcard]
    have hA : (maximalIdeal A).height = (m : ℕ∞) := by
      have := IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := A)
      rw [hdimA] at this
      exact_mod_cast this
    rw [hA]
    push_cast
    rfl

end

section

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]

theorem _root_.Desingularization.FunctorialResolution.FlatRegularParameters.exists_unit_mul_of_prime_principal_descends [IsRegularLocalRing B] [Module.Flat A B]
    (H3 : ∀ p : Ideal A, p.IsPrime → (p.map (algebraMap A B)).IsRadical) (y : B)
    (hyp : (Ideal.span {y}).IsPrime) (hy0 : y ≠ 0)
    (hcol : ∀ q q' : Ideal B, q.IsPrime → q'.IsPrime →
      q.comap (algebraMap A B) = q'.comap (algebraMap A B) → y ∈ q → y ∈ q') :
    ∃ (a : A) (c : Bˣ), algebraMap A B a = c * y := by
  classical
  have hdom : IsDomain B := _root_.Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.isDomain _
  set Q := Ideal.span {y} with hQ
  set p := Q.comap (algebraMap A B) with hp
  have hpp : p.IsPrime := Ideal.IsPrime.comap _
  have hymem : y ∈ p.map (algebraMap A B) := by
    rw [← (H3 p hpp).radical, Ideal.radical_eq_sInf, Submodule.mem_sInf]
    rintro (J : Ideal B) ⟨hJ, hJp⟩
    have hle : p ≤ Ideal.comap (algebraMap A B) J := fun a ha => Ideal.mem_comap.mpr (hJ (Ideal.mem_map_of_mem (algebraMap A B) ha))
    have : J.LiesOver (Ideal.comap (algebraMap A B) J) := ⟨rfl⟩
    have : Algebra.HasGoingDown A B := Algebra.HasGoingDown.of_flat
    obtain ⟨P, hPJ, hPp, hPl⟩ := Ideal.exists_ideal_le_liesOver_of_le (R := A) (S := B) (p := p)
      (q := Ideal.comap (algebraMap A B) J) J hle
    have hPc : P.comap (algebraMap A B) = p := (Ideal.LiesOver.over (P := P) (p := p)).symm
    exact hPJ (hcol Q P hyp hPp (by rw [hPc]) (Ideal.subset_span rfl))
  have hpQ : p.map (algebraMap A B) = Q := by
    apply le_antisymm Ideal.map_comap_le
    rw [hQ, Ideal.span_le, Set.singleton_subset_iff]
    exact hymem
  have hnot : ¬ (p.map (algebraMap A B) ≤ maximalIdeal B * Q) := by
    intro h
    rw [hpQ] at h
    obtain ⟨w, hw, hwy⟩ := Ideal.mem_mul_span_singleton.mp (h (Ideal.subset_span rfl))
    have h1 : (1 - w) * y = 0 := by rw [sub_mul, one_mul, hwy, sub_self]
    rcases mul_eq_zero.mp h1 with h2 | h2
    · have : w = 1 := by rw [sub_eq_zero] at h2; exact h2.symm
      exact (IsLocalRing.maximalIdeal.isMaximal B).ne_top ((Ideal.eq_top_iff_one _).mpr (this ▸ hw))
    · exact hy0 h2
  rw [Ideal.map_le_iff_le_comap, SetLike.not_le_iff_exists] at hnot
  obtain ⟨a, ha, hna⟩ := hnot
  have haQ : algebraMap A B a ∈ Q := ha
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp haQ
  have hcu : IsUnit c := by
    by_contra hcn
    exact hna (Ideal.mem_comap.mpr (Ideal.mem_mul_span_singleton.mpr ⟨c, (mem_maximalIdeal _).mpr hcn, hc⟩))
  exact ⟨a, hcu.unit, by rw [IsUnit.unit_spec, hc]⟩

theorem _root_.Desingularization.FunctorialResolution.FlatRegularParameters.exists_regular_system_descending [IsRegularLocalRing A] [IsRegularLocalRing B] [IsLocalHom (algebraMap A B)] [Module.Flat A B]
    (H3 : ∀ p : Ideal A, p.IsPrime → (p.map (algebraMap A B)).IsRadical) {N : Type} [Finite N] {m' : ℕ}
    (z' : Fin m' → B) (hz' : Ideal.span (Set.range z') = maximalIdeal B) (hdim' : ringKrullDim B = m')
    (σ' : N → Fin m') (hσ' : Function.Injective σ')
    (hcol : ∀ n (q q' : Ideal B), q.IsPrime → q'.IsPrime →
      q.comap (algebraMap A B) = q'.comap (algebraMap A B) → z' (σ' n) ∈ q → z' (σ' n) ∈ q') :
    ∃ (a : N → A) (c : N → Bˣ), (∀ n, algebraMap A B (a n) = c n * z' (σ' n)) ∧
      ∃ (m : ℕ) (z : Fin m → A) (σ : N → Fin m), Ideal.span (Set.range z) = maximalIdeal A ∧
        ringKrullDim A = m ∧ Function.Injective σ ∧ ∀ n, z (σ n) = a n := by
  classical
  have hover : maximalIdeal A = Ideal.comap (algebraMap A B) (maximalIdeal B) :=
    Ideal.LiesOver.over (P := maximalIdeal B) (p := maximalIdeal A)
  have hzm : ∀ i, z' i ∈ maximalIdeal B := fun i => hz' ▸ Ideal.subset_span ⟨i, rfl⟩
  have hne : ∀ i, z' i ≠ 0 := by
    intro i h0
    have h1 : ∑ j, (Pi.single i (1 : B) : Fin m' → B) j * z' j ∈ maximalIdeal B ^ 2 := by
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_apply, hj]) (by simp)]
      simp [h0]
    have h2 := _root_.Desingularization.FunctorialResolution.CotangentIndependence.coeff_mem_maximalIdeal_of_sum_mem_sq z' hz' hdim' _ h1 i
    simp only [Pi.single_eq_same] at h2
    exact (IsLocalRing.maximalIdeal.isMaximal B).ne_top ((Ideal.eq_top_iff_one _).mpr h2)
  have hprime : ∀ i, (Ideal.span {z' i}).IsPrime := by
    intro i
    have h := _root_.Desingularization.NormalCrossings.CoordinateIdeals.isPrime_span_image hz' hdim' {i}
    simpa using h
  choose a c hac using fun n => _root_.Desingularization.FunctorialResolution.FlatRegularParameters.exists_unit_mul_of_prime_principal_descends H3 (z' (σ' n)) (hprime _) (hne _) (hcol n)
  refine ⟨a, c, hac, ?_⟩
  apply _root_.Desingularization.FunctorialResolution.CotangentIndependence.exists_regular_system_extending a
  · intro n
    have : algebraMap A B (a n) ∈ maximalIdeal B := by
      rw [hac]; exact Ideal.mul_mem_left _ _ (hzm _)
    rw [hover]; exact this
  · intro d _ hd n
    let g : N → B := fun n => algebraMap A B (d n) * c n
    let e : Fin m' → B := Function.extend σ' g (0 : Fin m' → B)
    have hsum : ∑ i, e i * z' i = algebraMap A B (∑ n, d n * a n) := by
      rw [map_sum]
      have h1 : ∑ i, e i * z' i = ∑ i ∈ Finset.univ.map ⟨σ', hσ'⟩, e i * z' i := by
        refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_).symm
        have hni : ¬ ∃ n, σ' n = i := by
          rintro ⟨n, rfl⟩; exact hi (Finset.mem_map_of_mem _ (Finset.mem_univ n))
        simp [e, Function.extend_apply' g (0 : Fin m' → B) i hni]
      rw [h1, Finset.sum_map]
      refine Finset.sum_congr rfl fun n _ => ?_
      simp only [Function.Embedding.coeFn_mk, e, hσ'.extend_apply, g, map_mul, hac]
      ring
    have hmem : ∑ i, e i * z' i ∈ maximalIdeal B ^ 2 := by
      rw [hsum]
      have h1 := Ideal.mem_map_of_mem (algebraMap A B) hd
      have hle : (maximalIdeal A).map (algebraMap A B) ≤ maximalIdeal B :=
        Ideal.map_le_iff_le_comap.mpr (le_of_eq hover)
      rw [pow_two, Ideal.map_mul] at h1
      rw [pow_two]
      exact Ideal.mul_mono hle hle h1
    have h2 := _root_.Desingularization.FunctorialResolution.CotangentIndependence.coeff_mem_maximalIdeal_of_sum_mem_sq z' hz' hdim' e hmem (σ' n)
    simp only [e, hσ'.extend_apply, g] at h2
    have h3 : algebraMap A B (d n) ∈ maximalIdeal B := by
      have := Ideal.mul_mem_right (↑(c n)⁻¹ : B) _ h2
      rwa [mul_assoc, Units.mul_inv, mul_one] at this
    rw [hover]; exact h3

end

end

end Desingularization.FunctorialResolution.FlatRegularParameters.RegularSystems
