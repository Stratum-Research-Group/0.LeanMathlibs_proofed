import Desingularization.AlgebraicIndependence.RegularLocalRingQuotient
import Desingularization.FunctorialResolution.SncCharts.Definitions
import Desingularization.LogResolution.MonomialFactorization.MonomialFactorization
import Mathlib
namespace Desingularization.FunctorialResolution.SncCharts.Descent.Retractions
open IsLocalRing

universe u

section

theorem _root_.Desingularization.FunctorialResolution.SncCharts.Descent.linearIndependent_cotangent_iff {R : Type*} [CommRing R] [IsLocalRing R] {ι : Type*} [Fintype ι] (x : ι → R)
    (hx : ∀ i, x i ∈ maximalIdeal R) :
    LinearIndependent (ResidueField R) (fun i => (maximalIdeal R).toCotangent ⟨x i, hx i⟩) ↔
      ∀ a : ι → R, ∑ i, a i * x i ∈ maximalIdeal R ^ 2 → ∀ i, a i ∈ maximalIdeal R := by
  have key : ∀ a : ι → R, (∑ i, residue R (a i) • (maximalIdeal R).toCotangent ⟨x i, hx i⟩) =
      (maximalIdeal R).toCotangent ⟨∑ i, a i * x i, Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (hx i)⟩ := by
    intro a
    have e : (⟨∑ i, a i * x i, Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (hx i)⟩ : maximalIdeal R) =
        ∑ i, a i • (⟨x i, hx i⟩ : maximalIdeal R) := Subtype.ext (by simp [smul_eq_mul])
    rw [e, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, ← IsLocalRing.ResidueField.algebraMap_eq, algebraMap_smul]
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro H a ha i
    have h0 := H (fun i => residue R (a i)) (by rw [key]; exact (Ideal.toCotangent_eq_zero _ _).2 ha) i
    exact (residue_eq_zero_iff _).1 h0
  · intro H g hg i
    choose a ha using fun i => IsLocalRing.residue_surjective (R := R) (g i)
    have hg' : ∑ i, residue R (a i) • (maximalIdeal R).toCotangent ⟨x i, hx i⟩ = 0 := by
      simpa [ha] using hg
    rw [key, Ideal.toCotangent_eq_zero] at hg'
    rw [← ha i]
    exact (residue_eq_zero_iff _).2 (H a hg' i)

end

section

variable {R R' : Type u} [CommRing R] [IsLocalRing R] [CommRing R'] [IsLocalRing R']

theorem _root_.Desingularization.FunctorialResolution.SncCharts.Descent.retraction_mem_maximalIdeal (ι : R →+* R') (ρ : R' →+* R) (hρι : ∀ x, ρ (ι x) = x)
    (hkerm : RingHom.ker ρ ≤ maximalIdeal R') {x : R'} (hx : x ∈ maximalIdeal R') : ρ x ∈ maximalIdeal R := by
  by_contra h
  have hu : IsUnit (ρ x) := by
    by_contra h'
    exact h ((IsLocalRing.mem_maximalIdeal _).2 h')
  have h1 : x - ι (ρ x) ∈ maximalIdeal R' := hkerm (by simp [RingHom.mem_ker, hρι])
  have h2 : ι (ρ x) ∈ maximalIdeal R' := by
    have := Ideal.sub_mem _ hx h1
    simpa using this
  exact (IsLocalRing.mem_maximalIdeal _).1 h2 (hu.map ι)

theorem _root_.Desingularization.FunctorialResolution.SncCharts.Descent.radical_span_eq_of_retract (ι : R →+* R') (ρ : R' →+* R) (hρι : ∀ x, ρ (ι x) = x) (t : R) (P : R')
    (hrad : (Ideal.span {ι t}).radical = (Ideal.span {P}).radical) :
    (Ideal.span {t}).radical = (Ideal.span {ρ P}).radical := by
  apply le_antisymm
  · rw [Ideal.radical_le_radical_iff, Ideal.span_singleton_le_iff_mem]
    have h1 : ι t ∈ (Ideal.span {P}).radical := hrad ▸ Ideal.le_radical (Ideal.mem_span_singleton_self _)
    obtain ⟨n, hn⟩ := h1
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 hn
    refine ⟨n, Ideal.mem_span_singleton'.2 ⟨ρ a, ?_⟩⟩
    have := congrArg ρ ha
    rw [map_mul, map_pow, hρι] at this
    exact this
  · rw [Ideal.radical_le_radical_iff, Ideal.span_singleton_le_iff_mem]
    have h1 : P ∈ (Ideal.span {ι t}).radical := hrad ▸ Ideal.le_radical (Ideal.mem_span_singleton_self _)
    obtain ⟨n, hn⟩ := h1
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 hn
    refine ⟨n, Ideal.mem_span_singleton'.2 ⟨ρ a, ?_⟩⟩
    have := congrArg ρ ha
    rw [map_mul, map_pow, hρι] at this
    exact this

theorem _root_.Desingularization.FunctorialResolution.SncCharts.Descent.maximalIdeal_le_jacobson : maximalIdeal R' ≤ Ring.jacobson R' := by
  rw [Ring.jacobson_eq_sInf_isMaximal]
  refine le_sInf fun J hJ => ?_
  rw [IsLocalRing.eq_maximalIdeal hJ]

end

section

variable {R R' : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [CommRing R'] [IsLocalRing R']

theorem _root_.Desingularization.FunctorialResolution.SncCharts.Descent.not_mem_span_singleton_of_ne {N : ℕ} (z : Fin N → R')
    (hzi : ∀ a : Fin N → R', ∑ i, a i * z i ∈ maximalIdeal R' ^ 2 → ∀ i, a i ∈ maximalIdeal R')
    {i j : Fin N} (hij : i ≠ j) : z j ∉ Ideal.span {z i} := by
  intro h
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 h
  have := hzi (fun l => if l = j then 1 else if l = i then -r else 0) (by
    have e : ∑ l, (if l = j then (1 : R') else if l = i then -r else 0) * z l = z j - r * z i := by
      rw [Fintype.sum_eq_add j i (Ne.symm hij) (by intro x hx; simp [hx.1, hx.2])]
      simp [hij]; ring
    rw [e, hr, sub_self]; exact Ideal.zero_mem _) j
  simp at this

end

section

variable {R R' : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [CommRing R'] [IsLocalRing R']

theorem _root_.Desingularization.FunctorialResolution.SncCharts.Descent.mem_span_retraction [IsDomain R'] (ι : R →+* R') (ρ : R' →+* R) (hρι : ∀ x, ρ (ι x) = x)
    (hprime : ∀ p : Ideal R, p.IsPrime → (p.map ι).IsPrime) (t : R) {N : ℕ} (z : Fin N → R')
    (hzi : ∀ a : Fin N → R', ∑ i, a i * z i ∈ maximalIdeal R' ^ 2 → ∀ i, a i ∈ maximalIdeal R')
    (hpr : ∀ i, (Ideal.span {z i}).IsPrime) (S : Finset (Fin N))
    (hrad : (Ideal.span {ι t}).radical = (Ideal.span {∏ i ∈ S, z i}).radical) {i : Fin N} (hi : i ∈ S) :
    z i ∈ Ideal.span {ι (ρ (z i))} := by
  classical
  have hPi : Ideal.span {∏ i ∈ S, z i} ≤ Ideal.span {z i} :=
    Ideal.span_singleton_le_span_singleton.2 (Finset.dvd_prod_of_mem z hi)
  have hti : ι t ∈ Ideal.span {z i} := by
    have : ι t ∈ (Ideal.span {∏ i ∈ S, z i}).radical :=
      hrad ▸ Ideal.le_radical (Ideal.mem_span_singleton_self _)
    exact (hpr i).radical_le_iff.2 hPi this
  set p : Ideal R := (Ideal.span {z i}).comap ι with hp
  have : p.IsPrime := Ideal.comap_isPrime _ _
  have hQ := hprime p inferInstance
  have htQ : ι t ∈ p.map ι := Ideal.mem_map_of_mem _ (show t ∈ p from hti)
  have hPQ : ∏ i ∈ S, z i ∈ p.map ι := by
    have h1 : ∏ i ∈ S, z i ∈ (Ideal.span {ι t}).radical :=
      hrad ▸ Ideal.le_radical (Ideal.mem_span_singleton_self _)
    exact hQ.radical_le_iff.2 (Ideal.span_singleton_le_iff_mem _ |>.2 htQ) h1
  obtain ⟨j, hjS, hjQ⟩ := hQ.prod_mem_iff.1 hPQ
  have hji : j = i := by
    by_contra hne
    exact _root_.Desingularization.FunctorialResolution.SncCharts.Descent.not_mem_span_singleton_of_ne z hzi (Ne.symm hne) (Ideal.map_comap_le hjQ)
  subst hji
  have hle : p.map ι ≤ Ideal.span {ι (ρ (z j))} := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    obtain ⟨f, hf⟩ := Ideal.mem_span_singleton'.1 (show ι a ∈ Ideal.span {z j} from ha)
    have e : a = ρ f * ρ (z j) := by rw [← hρι a, ← hf, map_mul]
    show ι a ∈ Ideal.span {ι (ρ (z j))}
    rw [e, map_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  exact hle hjQ

end

section

variable {R R' : Type u} [CommRing R] [IsLocalRing R] [CommRing R'] [IsLocalRing R']

theorem _root_.Desingularization.FunctorialResolution.SncCharts.Descent.linearIndependent_cotangent_sum_elim (ι : R →+* R') (ρ : R' →+* R) (hρι : ∀ x, ρ (ι x) = x)
    (hιm : ∀ x ∈ maximalIdeal R, ι x ∈ maximalIdeal R') (hkerm : RingHom.ker ρ ≤ maximalIdeal R')
    {κ : Type*} [Fintype κ] (u : κ → R') (hum : ∀ j, u j ∈ maximalIdeal R') (huρ : ∀ j, ρ (u j) = 0)
    (hind : ∀ b : κ → R, ∑ j, ι (b j) * u j ∈ maximalIdeal R' ^ 2 → ∀ j, b j ∈ maximalIdeal R)
    {N : ℕ} (z : Fin N → R') (hzm : ∀ i, z i ∈ maximalIdeal R') (S : Finset (Fin N))
    (hzS : ∀ a : S → R', ∑ i, a i * z i ∈ maximalIdeal R' ^ 2 → ∀ i, a i ∈ maximalIdeal R')
    (g : Fin N → R') (hg : ∀ i ∈ S, z i = g i * ι (ρ (z i))) :
    ∀ a : S ⊕ κ → R', ∑ x, a x * Sum.elim (fun i : S => z i) u x ∈ maximalIdeal R' ^ 2 →
      ∀ x, a x ∈ maximalIdeal R' := by
  intro a ha
  rw [Fintype.sum_sum_type] at ha
  simp only [Sum.elim_inl, Sum.elim_inr] at ha
  have hsq : ∀ x y, x ∈ maximalIdeal R' → y ∈ maximalIdeal R' → x * y ∈ maximalIdeal R' ^ 2 := by
    intro x y hx hy; rw [pow_two]; exact Ideal.mul_mem_mul hx hy
  have hρm : ∀ x ∈ maximalIdeal R', ρ x ∈ maximalIdeal R := fun x hx => _root_.Desingularization.FunctorialResolution.SncCharts.Descent.retraction_mem_maximalIdeal ι ρ hρι hkerm hx
  have hιsq : ∀ x ∈ maximalIdeal R ^ 2, ι x ∈ maximalIdeal R' ^ 2 := by
    intro x hx
    have hle : (maximalIdeal R ^ 2).map ι ≤ maximalIdeal R' ^ 2 := by
      rw [Ideal.map_pow, pow_two, pow_two]
      have : (maximalIdeal R).map ι ≤ maximalIdeal R' := Ideal.map_le_iff_le_comap.2 hιm
      exact Ideal.mul_mono this this
    exact hle (Ideal.mem_map_of_mem _ hx)
  have hρsq : ∀ x ∈ maximalIdeal R' ^ 2, ρ x ∈ maximalIdeal R ^ 2 := by
    intro x hx
    have hle : (maximalIdeal R' ^ 2).map ρ ≤ maximalIdeal R ^ 2 := by
      rw [Ideal.map_pow, pow_two, pow_two]
      have : (maximalIdeal R').map ρ ≤ maximalIdeal R := Ideal.map_le_iff_le_comap.2 hρm
      exact Ideal.mul_mono this this
    exact hle (Ideal.mem_map_of_mem _ hx)
  have hker : ∀ x, x - ι (ρ x) ∈ maximalIdeal R' := fun x => hkerm (by simp [RingHom.mem_ker, hρι])
  set X := ∑ i : S, a (Sum.inl i) * z i + ∑ j, a (Sum.inr j) * u j with hX
  have hA : ∑ i : S, a (Sum.inl i) * z i = ∑ i : S, (a (Sum.inl i) * g i) * ι (ρ (z i)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc, ← hg i i.2]
  have hιρX : ι (ρ X) = ∑ i : S, ι (ρ (a (Sum.inl i) * g i)) * ι (ρ (z i)) := by
    rw [hX, hA]
    simp [map_sum, map_mul, hρι, huρ]
  have hB : ∑ j, a (Sum.inr j) * u j ∈ maximalIdeal R' ^ 2 := by
    have e : ∑ j, a (Sum.inr j) * u j = X - ι (ρ X) -
        ∑ i : S, (a (Sum.inl i) * g i - ι (ρ (a (Sum.inl i) * g i))) * ι (ρ (z i)) := by
      rw [hιρX, hX, hA]
      simp only [sub_mul, Finset.sum_sub_distrib]
      ring
    rw [e]
    refine Ideal.sub_mem _ (Ideal.sub_mem _ ha (hιsq _ (hρsq _ ha))) (Ideal.sum_mem _ fun i _ => ?_)
    exact hsq _ _ (hker _) (hιm _ (hρm _ (hzm i)))
  have hb : ∀ j, a (Sum.inr j) ∈ maximalIdeal R' := by
    have h2 : ∑ j, ι (ρ (a (Sum.inr j))) * u j ∈ maximalIdeal R' ^ 2 := by
      have e : ∑ j, ι (ρ (a (Sum.inr j))) * u j =
          ∑ j, a (Sum.inr j) * u j - ∑ j, (a (Sum.inr j) - ι (ρ (a (Sum.inr j)))) * u j := by
        simp only [sub_mul, Finset.sum_sub_distrib]; ring
      rw [e]
      exact Ideal.sub_mem _ hB (Ideal.sum_mem _ fun j _ => hsq _ _ (hker _) (hum j))
    intro j
    have := Ideal.add_mem _ (hιm _ (hind _ h2 j)) (hker (a (Sum.inr j)))
    simpa using this
  have hAm : ∑ i : S, a (Sum.inl i) * z i ∈ maximalIdeal R' ^ 2 := by
    have := Ideal.sub_mem _ ha hB
    rwa [hX, add_sub_cancel_right] at this
  rintro (i | j)
  · exact hzS _ hAm i
  · exact hb j

end

section

open Module in
theorem _root_.Desingularization.FunctorialResolution.SncCharts.Descent.exists_superset_span_eq_top {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] {N : ℕ}
    (cz : Fin N → V) (hz : LinearIndependent K cz) (hfin : finrank K V = N) {κ : Type*} [Fintype κ]
    (S : Finset (Fin N)) (cu : κ → V) (hF : LinearIndependent K (Sum.elim (fun i : S => cz i) cu)) :
    ∃ T : Finset (Fin N), S ⊆ T ∧ T.card + Fintype.card κ ≤ N ∧
      Submodule.span K (Set.range (Sum.elim (fun i : T => cz i) cu)) = ⊤ := by
  classical
  set cF := Sum.elim (fun i : S => cz i) cu with hcF
  obtain ⟨b, hbt, hsb, htb, hbli⟩ := exists_linearIndepOn_extension (v := id) (s := Set.range cF)
    (t := Set.range cF ∪ Set.range cz) ((linearIndepOn_id_range_iff hF.injective).2 hF) Set.subset_union_left
  set T : Finset (Fin N) := Finset.univ.filter (fun i => i ∈ S ∨ (cz i ∉ Set.range cF ∧ cz i ∈ b)) with hT
  have hST : S ⊆ T := fun i hi => by simp [hT, hi]
  set cG := Sum.elim (fun i : T => cz i) cu with hcG
  have hsub : Set.range cG ⊆ b := by
    rintro _ ⟨i | j, rfl⟩
    · have hi := i.2
      simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rcases hi with h | h
      · exact hsb ⟨Sum.inl ⟨i, h⟩, rfl⟩
      · exact h.2
    · exact hsb ⟨Sum.inr j, rfl⟩
  have hinj : Function.Injective cG := by
    rintro (i | j) (i' | j') h
    · exact congrArg Sum.inl (Subtype.ext (hz.injective h))
    · exfalso
      have hi := i.2
      simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rcases hi with hS | hS
      · have := hF.injective (show cF (Sum.inl ⟨i, hS⟩) = cF (Sum.inr j') from h)
        exact Sum.inl_ne_inr this
      · exact hS.1 ⟨Sum.inr j', h.symm⟩
    · exfalso
      have hi := i'.2
      simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rcases hi with hS | hS
      · have := hF.injective (show cF (Sum.inr j) = cF (Sum.inl ⟨i', hS⟩) from h)
        exact Sum.inr_ne_inl this
      · exact hS.1 ⟨Sum.inr j, h⟩
    · exact congrArg Sum.inr
        (Sum.inr_injective (hF.injective (show cF (Sum.inr j) = cF (Sum.inr j') from h)))
  have hGli : LinearIndependent K cG := (linearIndepOn_id_range_iff hinj).1 (hbli.mono hsub)
  refine ⟨T, hST, ?_, ?_⟩
  · have := hGli.fintype_card_le_finrank
    rw [Fintype.card_sum, Fintype.card_coe, hfin] at this
    exact this
  · have hztop : Submodule.span K (Set.range cz) = ⊤ :=
      hz.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, hfin])
    have hbG : b ⊆ Set.range cG := by
      intro x hx
      by_cases hxF : x ∈ Set.range cF
      · obtain ⟨i | j, rfl⟩ := hxF
        · exact ⟨Sum.inl ⟨i, hST i.2⟩, rfl⟩
        · exact ⟨Sum.inr j, rfl⟩
      · rcases hbt hx with h | ⟨i, rfl⟩
        · exact absurd h hxF
        · exact ⟨Sum.inl ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inr ⟨hxF, hx⟩⟩⟩, rfl⟩
    rw [eq_top_iff, ← hztop]
    refine Submodule.span_le.2 fun x hx => ?_
    have h1 : x ∈ Submodule.span K (id '' b) := htb ⟨x, Set.subset_union_right hx, rfl⟩
    rw [Set.image_id] at h1
    exact Submodule.span_mono hbG h1

end

section

variable {R R' : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [CommRing R'] [IsLocalRing R']

theorem _root_.Desingularization.FunctorialResolution.SncCharts.Descent.isSimpleNormalCrossing_of_retract [IsNoetherianRing R'] (ι : R →+* R') (ρ : R' →+* R) (hρι : ∀ x, ρ (ι x) = x)
    (hιm : ∀ x ∈ maximalIdeal R, ι x ∈ maximalIdeal R')
    {κ : Type} [Fintype κ] (u : κ → R') (hum : ∀ j, u j ∈ maximalIdeal R')
    (hker : RingHom.ker ρ = Ideal.span (Set.range u))
    (hind : ∀ b : κ → R, ∑ j, ι (b j) * u j ∈ maximalIdeal R' ^ 2 → ∀ j, b j ∈ maximalIdeal R)
    (hprime : ∀ p : Ideal R, p.IsPrime → (p.map ι).IsPrime) (t : R)
    (h : _root_.Desingularization.FunctorialResolution.SncCharts.IsSimpleNormalCrossing R' (Ideal.span {ι t}) (Fin.elim0 : Fin 0 → Ideal R')) :
    _root_.Desingularization.FunctorialResolution.SncCharts.IsSimpleNormalCrossing R (Ideal.span {t}) (Fin.elim0 : Fin 0 → Ideal R) := by
  classical
  obtain ⟨-, N, z, hz, hdim, S, -, hrad, -, -⟩ := h
  have hkerm : RingHom.ker ρ ≤ maximalIdeal R' :=
    hker ▸ Ideal.span_le.2 (by rintro _ ⟨j, rfl⟩; exact hum j)
  have huρ : ∀ j, ρ (u j) = 0 := fun j => (RingHom.mem_ker).1 (hker ▸ Ideal.subset_span ⟨j, rfl⟩)
  have hρm : ∀ x ∈ maximalIdeal R', ρ x ∈ maximalIdeal R := fun x hx => _root_.Desingularization.FunctorialResolution.SncCharts.Descent.retraction_mem_maximalIdeal ι ρ hρι hkerm hx
  have hzm : ∀ i, z i ∈ maximalIdeal R' := fun i => hz ▸ Ideal.subset_span ⟨i, rfl⟩
  have hrange : ∀ {α : Type} [Fintype α] {M : Type u} (f : α → M),
      (Set.range f).ncard ≤ Fintype.card α := by
    intro α _ M f
    rw [← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image, Set.ncard_coe_finset]
    exact Finset.card_image_le.trans (by simp)
  have : IsRegularLocalRing R' := IsRegularLocalRing.of_spanFinrank_maximalIdeal_le _ (by
    rw [hdim, ← hz]
    have h1 := Submodule.spanFinrank_span_le_ncard_of_finite (R := R') (Set.finite_range z)
    have h2 := hrange z
    rw [Fintype.card_fin] at h2
    exact_mod_cast h1.trans h2)
  have hli := _root_.Desingularization.LogResolution.RegularSystemMonomials.linearIndependent_toCotangent_of_span_eq_maximalIdeal z hz hdim hzm
  have hzi := (_root_.Desingularization.FunctorialResolution.SncCharts.Descent.linearIndependent_cotangent_iff z hzm).1 hli
  have : IsDomain R' := _root_.Desingularization.LocalCoordinates.RegularAndNormalCrossings.RegularLocalRing.isDomain R'
  have hpr := _root_.Desingularization.LocalCoordinates.RegularAndNormalCrossings.RegularLocalRing.isPrime_span_singleton z hzm hli
  have hg : ∀ i ∈ S, ∃ g, z i = g * ι (ρ (z i)) := fun i hi => by
    obtain ⟨g, hg⟩ := Ideal.mem_span_singleton'.1 (_root_.Desingularization.FunctorialResolution.SncCharts.Descent.mem_span_retraction ι ρ hρι hprime t z hzi hpr S hrad hi)
    exact ⟨g, hg.symm⟩
  choose! g hg using hg
  have hzS := (_root_.Desingularization.FunctorialResolution.SncCharts.Descent.linearIndependent_cotangent_iff (fun i : S => z i) (fun i => hzm i)).1
    (hli.comp (Subtype.val : S → Fin N) Subtype.val_injective)
  have hFm : ∀ x, Sum.elim (fun i : S => z i) u x ∈ maximalIdeal R' := by
    rintro (i | j); exacts [hzm i, hum j]
  have hF := (_root_.Desingularization.FunctorialResolution.SncCharts.Descent.linearIndependent_cotangent_iff _ hFm).2 (_root_.Desingularization.FunctorialResolution.SncCharts.Descent.linearIndependent_cotangent_sum_elim ι ρ hρι hιm hkerm u hum huρ hind z hzm S hzS g hg)
  have hfin : Module.finrank (ResidueField R') (CotangentSpace R') = N := by
    have h := (IsRegularLocalRing.iff_finrank_cotangentSpace R').mp inferInstance
    rw [hdim] at h; exact_mod_cast h
  obtain ⟨T, hST, hcard, hspan⟩ := _root_.Desingularization.FunctorialResolution.SncCharts.Descent.exists_superset_span_eq_top _ hli hfin S
    (fun j => (maximalIdeal R').toCotangent ⟨u j, hum j⟩) (by
      convert hF using 1; funext x; cases x <;> rfl)
  set G : T ⊕ κ → R' := Sum.elim (fun i : T => z i) u with hG
  have hGm : ∀ x, G x ∈ maximalIdeal R' := by rintro (i | j); exacts [hzm i, hum j]
  have hspan' : Submodule.span R' (Set.range (fun x => (⟨G x, hGm x⟩ : maximalIdeal R'))) = ⊤ := by
    rw [← CotangentSpace.span_image_eq_top_iff, ← Set.range_comp]
    have e : ((maximalIdeal R').toCotangent ∘ fun x => (⟨G x, hGm x⟩ : maximalIdeal R')) =
        Sum.elim (fun i : T => (maximalIdeal R').toCotangent ⟨z i, hzm i⟩)
          (fun j => (maximalIdeal R').toCotangent ⟨u j, hum j⟩) := by
      funext x; cases x <;> rfl
    rw [e]; exact hspan
  have hGspan : Ideal.span (Set.range G) = maximalIdeal R' := by
    have := congrArg (Submodule.map (maximalIdeal R').subtype) hspan'
    rw [Submodule.map_span, Submodule.map_subtype_top, ← Set.range_comp] at this
    exact this
  set y : T → R := fun i => ρ (z i) with hy
  have hyspan : Ideal.span (Set.range y) = maximalIdeal R := by
    apply le_antisymm
    · exact Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hρm _ (hzm i))
    · intro x hx
      have h1 : ι x ∈ Ideal.span (Set.range G) := hGspan ▸ hιm x hx
      obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 h1
      refine Ideal.mem_span_range_iff_exists_fun.2 ⟨fun i => ρ (c (Sum.inl i)), ?_⟩
      have h2 := congrArg ρ hc
      rw [hρι, map_sum, Fintype.sum_sum_type] at h2
      simpa [hG, hy, huρ] using h2
  have hdimle : ringKrullDim R' ≤ ringKrullDim R + Fintype.card κ := by
    have h1 := ringKrullDim_le_ringKrullDim_quotient_add_card (Finset.univ.image u) (by
      intro x hx
      apply _root_.Desingularization.FunctorialResolution.SncCharts.Descent.maximalIdeal_le_jacobson
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ] at hx
      obtain ⟨j, rfl⟩ := hx; exact hum j)
    have hsp : Ideal.span ((Finset.univ.image u : Finset R') : Set R') = RingHom.ker ρ := by
      rw [hker]; simp
    rw [hsp, ringKrullDim_eq_of_ringEquiv
      (RingHom.quotientKerEquivOfSurjective (f := ρ) (fun x => ⟨ι x, hρι x⟩))] at h1
    refine h1.trans (add_le_add le_rfl ?_)
    exact_mod_cast Finset.card_image_le.trans (by simp)
  have hRle : ringKrullDim R ≤ T.card := by
    refine (ringKrullDim_le_spanFinrank_maximalIdeal R).trans ?_
    rw [← hyspan]
    have h1 := Submodule.spanFinrank_span_le_ncard_of_finite (R := R) (Set.finite_range y)
    have h2 := hrange y
    rw [Fintype.card_coe] at h2
    exact_mod_cast h1.trans h2
  have hRdim : ringKrullDim R = T.card := by
    rw [hdim] at hdimle
    cases hR : ringKrullDim R with
    | bot => simp only [hR] at hdimle; simp at hdimle
    | coe d =>
      cases d with
      | top =>
        simp only [hR] at hRle
        have : ((T.card : ℕ∞) : WithBot ℕ∞) < ((⊤ : ℕ∞) : WithBot ℕ∞) :=
          WithBot.coe_lt_coe.2 (ENat.natCast_lt_top _)
        exact absurd hRle (not_le.2 (by exact_mod_cast this))
      | coe d =>
        simp only [hR] at hdimle hRle ⊢
        norm_cast at hdimle hRle ⊢
        omega
  set S' : Finset (Fin T.card) := Finset.univ.filter (fun k => (T.equivFin.symm k : Fin N) ∈ S) with hS'
  refine ⟨inferInstance, T.card, fun k => y (T.equivFin.symm k), ?_, hRdim, S', fun l => Fin.elim0 l, ?_,
    fun l => Fin.elim0 l, fun l => Fin.elim0 l⟩
  · rw [← hyspan]
    congr 1
    exact T.equivFin.symm.surjective.range_comp y
  · have hprod : ∏ k ∈ S', y (T.equivFin.symm k) = ρ (∏ i ∈ S, z i) := by
      rw [map_prod]
      refine Finset.prod_bij' (fun k _ => (T.equivFin.symm k : Fin N)) (fun i hi => T.equivFin ⟨i, hST hi⟩)
        ?_ ?_ ?_ ?_ ?_
      · intro k hk; simpa [hS'] using hk
      · intro i hi; simp [hS', hi]
      · intro k _; simp
      · intro i _; simp
      · intro k _; rfl
    rw [hprod]
    exact _root_.Desingularization.FunctorialResolution.SncCharts.Descent.radical_span_eq_of_retract ι ρ hρι t _ hrad

end

section

variable {R A : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [CommRing A] [IsNoetherianRing A]

theorem _root_.Desingularization.FunctorialResolution.SncCharts.Descent.isSimpleNormalCrossing_of_retraction_localization (ι₀ : R →+* A) (ε : A →+* R) (hε : ∀ r, ε (ι₀ r) = r)
    {κ : Type} [Fintype κ] [DecidableEq κ] (v : κ → A) (hv0 : ∀ j, ε (v j) = 0)
    (hker : RingHom.ker ε ≤ Ideal.span (Set.range v)) (δ : κ → A →+ R)
    (hδ : ∀ j f g, δ j (f * g) = ε f * δ j g + ε g * δ j f)
    (hδv : ∀ i j, δ j (v i) = if i = j then 1 else 0)
    (hprime : ∀ p : Ideal R, p.IsPrime → (p.map ι₀).IsPrime) (t : R)
    (h : _root_.Desingularization.FunctorialResolution.SncCharts.IsSimpleNormalCrossing (Localization.AtPrime ((maximalIdeal R).comap ε))
      (Ideal.span {algebraMap A (Localization.AtPrime ((maximalIdeal R).comap ε)) (ι₀ t)}) Fin.elim0) :
    _root_.Desingularization.FunctorialResolution.SncCharts.IsSimpleNormalCrossing R (Ideal.span {t}) (Fin.elim0 : Fin 0 → Ideal R) := by
  classical
  set P : Ideal A := (maximalIdeal R).comap ε with hP
  have hunit : ∀ y : P.primeCompl, IsUnit (ε y) := fun y => by
    by_contra hy
    exact y.2 (show ε y ∈ maximalIdeal R from (IsLocalRing.mem_maximalIdeal _).2 hy)
  let ρ : Localization.AtPrime P →+* R := IsLocalization.lift (M := P.primeCompl) hunit
  have hρa : ∀ a, ρ (algebraMap A (Localization.AtPrime P) a) = ε a := IsLocalization.lift_eq hunit
  let ι : R →+* Localization.AtPrime P := (algebraMap A (Localization.AtPrime P)).comp ι₀
  have hρι : ∀ x, ρ (ι x) = x := fun x => by simp [ι, hρa, hε]
  have hmem : ∀ a, algebraMap A (Localization.AtPrime P) a ∈ maximalIdeal (Localization.AtPrime P) ↔ a ∈ P :=
    fun a => IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime P) P a
  have hιm : ∀ x ∈ maximalIdeal R, ι x ∈ maximalIdeal (Localization.AtPrime P) := fun x hx =>
    (hmem _).2 (show ε (ι₀ x) ∈ maximalIdeal R by rw [hε]; exact hx)
  set u : κ → Localization.AtPrime P := fun j => algebraMap A _ (v j) with hu
  have hum : ∀ j, u j ∈ maximalIdeal (Localization.AtPrime P) := fun j =>
    (hmem _).2 (show ε (v j) ∈ maximalIdeal R by rw [hv0]; exact Ideal.zero_mem _)
  have hkerρ : RingHom.ker ρ = Ideal.span (Set.range u) := by
    apply le_antisymm
    · intro x hx
      obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl x
      have spec := IsLocalization.mk'_spec (Localization.AtPrime P) a s
      have h1 := congrArg ρ spec
      rw [map_mul, hρa, hρa, RingHom.mem_ker.1 hx, zero_mul] at h1
      have ha : a ∈ Ideal.span (Set.range v) := hker (RingHom.mem_ker.2 h1.symm)
      have ha' : algebraMap A (Localization.AtPrime P) a ∈ Ideal.span (Set.range u) := by
        have := Ideal.mem_map_of_mem (algebraMap A (Localization.AtPrime P)) ha
        rwa [Ideal.map_span, ← Set.range_comp] at this
      show IsLocalization.mk' (Localization.AtPrime P) a s ∈ _
      rw [IsLocalization.mk'_eq_mul_mk'_one]
      exact Ideal.mul_mem_right _ _ ha'
    · rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      exact RingHom.mem_ker.2 (by simp [hu, hρa, hv0])
  have hδP2 : ∀ j, ∀ g ∈ P ^ 2, δ j g ∈ maximalIdeal R := by
    intro j g hg
    rw [pow_two] at hg
    refine Submodule.mul_induction_on hg (fun p hp q hq => ?_) (fun x y hx hy => ?_)
    · rw [hδ]
      exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_right _ _ hq)
    · rw [map_add]; exact Ideal.add_mem _ hx hy
  have hind : ∀ b : κ → R, ∑ j, ι (b j) * u j ∈ maximalIdeal (Localization.AtPrime P) ^ 2 →
      ∀ j, b j ∈ maximalIdeal R := by
    intro b hb j
    set f : A := ∑ i, ι₀ (b i) * v i with hf
    have e : ∑ j, ι (b j) * u j = algebraMap A (Localization.AtPrime P) f := by
      simp [hf, ι, hu, map_sum, map_mul]
    rw [e, ← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow] at hb
    obtain ⟨⟨x1, x2⟩, hx⟩ := (IsLocalization.mem_map_algebraMap_iff P.primeCompl _).1 hb
    rw [← map_mul] at hx
    obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists P.primeCompl (Localization.AtPrime P)).1 hx
    have hsf : ((c : A) * x2) * f ∈ P ^ 2 := by
      have : (c : A) * (f * x2) ∈ P ^ 2 := hc ▸ Ideal.mul_mem_left _ _ x1.2
      rw [show (c : A) * x2 * f = (c : A) * (f * x2) by ring]; exact this
    have hεf : ε f = 0 := by simp [hf, map_sum, hv0]
    have hδf : δ j f = b j := by
      rw [hf, map_sum]
      simp only [hδ, hε, hv0, hδv, zero_mul, add_zero]
      simp
    have h1 := hδP2 j _ hsf
    rw [hδ, hεf, zero_mul, add_zero, hδf] at h1
    have hs : ε ((c : A) * x2) ∉ maximalIdeal R := (P.primeCompl.mul_mem c.2 x2.2 :)
    exact ((IsLocalRing.maximalIdeal.isMaximal R).isPrime.mem_or_mem h1).resolve_left hs
  have hprime' : ∀ p : Ideal R, p.IsPrime → (p.map ι).IsPrime := by
    intro p hp
    have hle : p.map ι₀ ≤ P := Ideal.map_le_iff_le_comap.2 fun x hx =>
      show ε (ι₀ x) ∈ maximalIdeal R by rw [hε]; exact IsLocalRing.le_maximalIdeal hp.ne_top hx
    have : (p.map ι₀).IsPrime := hprime p hp
    have h2 := IsLocalization.isPrime_of_isPrime_disjoint P.primeCompl (Localization.AtPrime P) (p.map ι₀)
      this (Set.disjoint_left.2 fun x hx1 hx2 => hx1 (hle hx2))
    rwa [Ideal.map_map] at h2
  exact _root_.Desingularization.FunctorialResolution.SncCharts.Descent.isSimpleNormalCrossing_of_retract ι ρ hρι hιm u hum hkerρ hind hprime' t h

end

end Desingularization.FunctorialResolution.SncCharts.Descent.Retractions
