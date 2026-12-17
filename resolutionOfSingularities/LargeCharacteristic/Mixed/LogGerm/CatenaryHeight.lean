import LargeCharacteristic.StatementExcellent

noncomputable section

universe u

namespace LargeCharacteristic.Mixed

open Order

private theorem catenaryHeight_covBy_of_length {α : Type*} [PartialOrder α] {p : LTSeries α}
    (h : p.length = height p.last) (i : Fin p.length) : p i.castSucc ⋖ p i.succ := by
  refine ⟨p.step i, fun z h1 h2 => ?_⟩
  have a1 := height_add_one_le h1
  have a2 := height_add_one_le h2
  rw [height_eq_index_of_length_eq_height_last h i.castSucc] at a1
  rw [height_eq_index_of_length_eq_height_last h i.succ] at a2
  simp only [Fin.val_castSucc, Fin.val_succ] at a1 a2
  have a3 : ((i : ℕ) : ℕ∞) + 1 + 1 ≤ (((i : ℕ) + 1 : ℕ) : ℕ∞) := le_trans (add_le_add a1 le_rfl) a2
  norm_cast at a3
  omega

private theorem catenaryHeight_height_head {α : Type*} [PartialOrder α] {p : LTSeries α}
    (h : p.length = height p.last) : height p.head = 0 := by
  have e := height_eq_index_of_length_eq_height_last h 0
  simpa [RelSeries.head] using e

private theorem catenaryHeight_asIdeal_eq_bot {R : Type u} [CommRing R] [IsDomain R]
    {x : PrimeSpectrum R} (hx : height x = 0) : x.asIdeal = ⊥ := by
  by_contra hne
  have hlt : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R) < x :=
    lt_of_le_of_ne (show (⊥ : Ideal R) ≤ x.asIdeal from bot_le)
      (fun h => hne (congrArg PrimeSpectrum.asIdeal h).symm)
  have a := height_add_one_le hlt
  rw [hx] at a
  simp at a

private theorem catenaryHeight_exists_nat {R : Type u} [CommRing R] [IsNoetherianRing R]
    (x : PrimeSpectrum R) : ∃ n : ℕ, height x = n := by
  have hx : height x ≠ ⊤ := by
    rw [← PrimeSpectrum.height_eq_orderHeight]
    exact Ideal.height_ne_top_of_isPrime
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hx
  exact ⟨n, hn.symm⟩

private theorem catenaryHeight_covBy_comap {C B : Type u} [CommRing C] [CommRing B] (f : C →+* B)
    (hf : Function.Surjective f) {x y : PrimeSpectrum B} (h : x ⋖ y) :
    PrimeSpectrum.comap f x ⋖ PrimeSpectrum.comap f y := by
  have hmono : StrictMono (PrimeSpectrum.comap f) := RingHom.strictMono_comap_of_surjective hf
  have hrefl : ∀ a b : PrimeSpectrum B,
      PrimeSpectrum.comap f a < PrimeSpectrum.comap f b → a < b := by
    intro a b hab
    have hle : a.asIdeal ≤ b.asIdeal := by
      have e := Ideal.map_mono (f := f)
        (show Ideal.comap f a.asIdeal ≤ Ideal.comap f b.asIdeal from hab.le)
      rwa [Ideal.map_comap_of_surjective f hf, Ideal.map_comap_of_surjective f hf] at e
    refine lt_of_le_of_ne (show a ≤ b from hle) ?_
    rintro rfl
    exact lt_irrefl _ hab
  refine ⟨hmono h.lt, fun z hxz hzy => ?_⟩
  have hker : RingHom.ker f ≤ z.asIdeal := by
    intro a ha
    apply hxz.le
    show a ∈ Ideal.comap f x.asIdeal
    rw [Ideal.mem_comap, RingHom.mem_ker.mp ha]
    exact x.asIdeal.zero_mem
  let w : PrimeSpectrum B := ⟨z.asIdeal.map f, Ideal.map_isPrime_of_surjective hf hker⟩
  have hw : PrimeSpectrum.comap f w = z := by
    ext1
    show Ideal.comap f (z.asIdeal.map f) = z.asIdeal
    rw [Ideal.comap_map_of_surjective' f hf, sup_eq_left.mpr hker]
  rw [← hw] at hxz hzy
  exact h.2 (hrefl _ _ hxz) (hrefl _ _ hzy)

theorem catenaryHeight_comap {C B : Type u} [CommRing C] [CommRing B] [IsDomain C] [IsDomain B]
    [IsNoetherianRing C] (hC : IsCatenaryRing C) (f : C →+* B) (hf : Function.Surjective f)
    (q : Ideal B) [q.IsPrime] :
    (q.comap f).height = (RingHom.ker f).height + q.height := by
  have : IsNoetherianRing B := isNoetherianRing_of_surjective C B f hf
  have hKp : (RingHom.ker f).IsPrime := RingHom.ker_isPrime f
  have hmono : StrictMono (PrimeSpectrum.comap f) := RingHom.strictMono_comap_of_surjective hf
  let K : PrimeSpectrum C := ⟨RingHom.ker f, hKp⟩
  let qq : PrimeSpectrum B := ⟨q, inferInstance⟩
  let Q : PrimeSpectrum C := PrimeSpectrum.comap f qq
  rw [show (q.comap f).height = height Q from PrimeSpectrum.height_eq_orderHeight Q,
    show (RingHom.ker f).height = height K from PrimeSpectrum.height_eq_orderHeight K,
    show q.height = height qq from PrimeSpectrum.height_eq_orderHeight qq]
  obtain ⟨k, hk⟩ := catenaryHeight_exists_nat K
  obtain ⟨m, hm⟩ := catenaryHeight_exists_nat qq
  obtain ⟨n, hn⟩ := catenaryHeight_exists_nat Q
  obtain ⟨p1, hp1l, hp1n⟩ := exists_series_of_height_eq_coe K hk
  obtain ⟨p2, hp2l, hp2n⟩ := exists_series_of_height_eq_coe qq hm
  obtain ⟨t, htl, htn⟩ := exists_series_of_height_eq_coe Q hn
  have h1 : p1.length = height p1.last := by rw [hp1l, hp1n, hk]
  have h2 : p2.length = height p2.last := by rw [hp2l, hp2n, hm]
  have h3 : t.length = height t.last := by rw [htl, htn, hn]
  let p2' := p2.map (PrimeSpectrum.comap f) hmono
  have hconn : p1.last = p2'.head := by
    rw [hp1l, LTSeries.head_map]
    ext1
    show RingHom.ker f = Ideal.comap f p2.head.asIdeal
    rw [catenaryHeight_asIdeal_eq_bot (catenaryHeight_height_head h2), RingHom.ker_eq_comap_bot]
  let s := p1.smash p2' hconn
  have hsl : s.last = t.last := by
    rw [RelSeries.last_smash, LTSeries.last_map, hp2l, htl]
  have hsh : s.head = t.head := by
    rw [RelSeries.head_smash]
    ext1
    rw [catenaryHeight_asIdeal_eq_bot (catenaryHeight_height_head h1),
      catenaryHeight_asIdeal_eq_bot (catenaryHeight_height_head h3)]
  have hcov : ∀ i : Fin (p1.length + p2'.length),
      p1.smash p2' hconn i.castSucc ⋖ p1.smash p2' hconn i.succ := by
    intro i
    induction i using Fin.addCases with
    | left j =>
      rw [RelSeries.smash_castAdd, RelSeries.smash_succ_castAdd]
      exact catenaryHeight_covBy_of_length h1 j
    | right j =>
      rw [RelSeries.smash_natAdd, RelSeries.smash_succ_natAdd]
      exact catenaryHeight_covBy_comap f hf (catenaryHeight_covBy_of_length h2 j)
  have key := hC s t hsh hsl hcov (catenaryHeight_covBy_of_length h3)
  have hslen : s.length = p1.length + p2.length := rfl
  rw [hslen, hp1n, hp2n, htn] at key
  rw [hn, hk, hm]
  exact_mod_cast key.symm

end LargeCharacteristic.Mixed

end
