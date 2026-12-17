import Mathlib
universe u v

namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FrobeniusMonomialExpansion

theorem mem_range_of_pow_mem (K : Type u) (L : Type v) [Field K] [CommRing L] [Algebra K L]
    [Algebra.FormallyUnramified K L] [Algebra.EssFiniteType K L] (p : ℕ) [hp : Fact (Nat.Prime p)] :
    (p : L) = 0 → ∀ (x : L), x ^ p ∈ (algebraMap K L).range → x ∈ (algebraMap K L).range := by
  intro hp0 x hx
  obtain ⟨a, ha⟩ := hx
  rcases subsingleton_or_nontrivial L with hL | hL
  · exact ⟨0, Subsingleton.elim _ _⟩
  have hinj : Function.Injective (algebraMap K L) := (algebraMap K L).injective
  haveI hcharL : CharP L p := (CharP.charP_iff_prime_eq_zero hp.out).2 hp0
  have hpK : (p : K) = 0 := by
    apply hinj
    rw [map_natCast, hp0, map_zero]
  haveI : CharP K p := (CharP.charP_iff_prime_eq_zero hp.out).2 hpK
  haveI : ExpChar K p := ExpChar.prime hp.out
  obtain ⟨m, hm⟩ := Ideal.exists_maximal L
  letI : Field (L ⧸ m) := Ideal.Quotient.field m
  haveI : Algebra.EssFiniteType K (L ⧸ m) := Algebra.EssFiniteType.comp K L (L ⧸ m)
  haveI : Algebra.IsSeparable K (L ⧸ m) := Algebra.FormallyUnramified.isSeparable K (L ⧸ m)
  set y : L ⧸ m := Ideal.Quotient.mk m x with hy
  have hyp : y ^ p = algebraMap K (L ⧸ m) a := by
    rw [hy, ← map_pow, ← ha]
    rfl
  haveI : IsPurelyInseparable K (IntermediateField.adjoin K ({y} : Set (L ⧸ m))) :=
    (IntermediateField.isPurelyInseparable_adjoin_simple_iff_pow_mem K (L ⧸ m) p).2
      ⟨1, ⟨a, by rw [pow_one, hyp]⟩⟩
  haveI : Algebra.IsSeparable K (IntermediateField.adjoin K ({y} : Set (L ⧸ m))) := Algebra.isSeparable_tower_bot_of_isSeparable K (IntermediateField.adjoin K ({y} : Set (L ⧸ m))) (L ⧸ m)
  obtain ⟨c, hc⟩ := IsPurelyInseparable.surjective_algebraMap_of_isSeparable K (IntermediateField.adjoin K ({y} : Set (L ⧸ m)))
    ⟨y, IntermediateField.mem_adjoin_simple_self K y⟩
  have hcy : algebraMap K (L ⧸ m) c = y := congrArg Subtype.val hc
  have hcp : c ^ p = a := by
    apply (algebraMap K (L ⧸ m)).injective
    rw [map_pow, hcy, hyp]
  haveI : IsReduced L := Algebra.FormallyUnramified.isReduced_of_field K L
  have hnil : (x - algebraMap K L c) ^ p = 0 := by
    rw [sub_pow_char, ← map_pow, hcp, ha, sub_self]
  have hz : x - algebraMap K L c = 0 := IsReduced.eq_zero _ ⟨p, hnil⟩
  exact ⟨c, (sub_eq_zero.1 hz).symm⟩

theorem algebraMap_surjective_of_pow_mem (A : Type u) (B : Type v) [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.FormallyUnramified A B] [Module.Finite A B] (p : ℕ) [Fact (Nat.Prime p)] :
    (p : B) = 0 → (∀ (x : B), x ^ p ∈ (algebraMap A B).range) → Function.Surjective (algebraMap A B) := by
  intro hp0 hall
  have cover : ∀ (m : Ideal A) [m.IsMaximal] (b : B),
      ∃ c : A, b - algebraMap A B c ∈ m • (⊤ : Submodule A B) := by
    intro m hm b
    rw [Ideal.smul_top_eq_map]
    set J : Ideal B := Ideal.map (algebraMap A B) m with hJ
    by_cases hJt : J = ⊤
    · exact ⟨0, by rw [hJt]; exact Submodule.mem_top⟩
    set P : Ideal A := J.comap (algebraMap A B) with hP
    have hmP : m ≤ P := Ideal.le_comap_map
    have hPt : P ≠ ⊤ := by
      intro h
      apply hJt
      rw [Ideal.eq_top_iff_one]
      have : (1 : A) ∈ P := by rw [h]; exact Submodule.mem_top
      simpa [hP] using this
    have hPm : P = m := (hm.eq_of_le hPt hmP).symm
    haveI : P.IsMaximal := hPm ▸ hm
    letI : Field (A ⧸ P) := Ideal.Quotient.field P
    haveI : Algebra.FormallyUnramified A (B ⧸ J) := Algebra.FormallyUnramified.quotient J
    haveI : Algebra.FormallyUnramified (A ⧸ P) (B ⧸ J) :=
      Algebra.FormallyUnramified.of_restrictScalars A (A ⧸ P) (B ⧸ J)
    haveI : Module.Finite (A ⧸ P) (B ⧸ J) := Module.Finite.of_restrictScalars_finite A (A ⧸ P) (B ⧸ J)
    have hp0' : (p : B ⧸ J) = 0 := by
      rw [← map_natCast (Ideal.Quotient.mk J), hp0, map_zero]
    obtain ⟨a', ha'⟩ := hall b
    have hb : (Ideal.Quotient.mk J b) ^ p ∈ (algebraMap (A ⧸ P) (B ⧸ J)).range :=
      ⟨Ideal.Quotient.mk P a', by rw [← map_pow, ← ha']; rfl⟩
    obtain ⟨k, hk⟩ := mem_range_of_pow_mem (A ⧸ P) (B ⧸ J) p hp0' _ hb
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective k
    refine ⟨c, ?_⟩
    show b - algebraMap A B c ∈ J
    rw [← Ideal.Quotient.eq]
    rw [← hk]
    rfl
  let N : Submodule A B := LinearMap.range (Algebra.linearMap A B)
  have htop : N = ⊤ := by
    let Ann : Ideal A := Module.annihilator A (B ⧸ N)
    have hAnn : Ann = ⊤ := by
      by_contra hne
      obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal Ann hne
      have hfg : (⊤ : Submodule A (B ⧸ N)).FG := Module.Finite.fg_top
      have hsm : (⊤ : Submodule A (B ⧸ N)) ≤ m • ⊤ := by
        intro q _
        obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective N q
        obtain ⟨c, hc⟩ := cover m b
        have hbq : Submodule.Quotient.mk (p := N) b = N.mkQ (b - algebraMap A B c) := by
          have h0 : Submodule.Quotient.mk (p := N) (algebraMap A B c) = 0 :=
            (Submodule.Quotient.mk_eq_zero N).2 ⟨c, rfl⟩
          rw [LinearMap.map_sub, Submodule.mkQ_apply, Submodule.mkQ_apply, h0, sub_zero]
        rw [hbq]
        have : N.mkQ (b - algebraMap A B c) ∈ (m • (⊤ : Submodule A B)).map N.mkQ :=
          Submodule.mem_map_of_mem hc
        rwa [Submodule.map_smul'', Submodule.map_top, Submodule.range_mkQ] at this
      obtain ⟨r, hr1, hr⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul m ⊤ hfg hsm
      have hrAnn : r ∈ Ann := by
        rw [Module.mem_annihilator]
        intro q
        exact hr q Submodule.mem_top
      have h1 : (1 : A) ∈ m := by
        have := m.sub_mem (hle hrAnn) hr1
        simpa using this
      exact hm.ne_top ((Ideal.eq_top_iff_one m).2 h1)
    rw [eq_top_iff]
    intro b _
    have h1 : (1 : A) ∈ Ann := by rw [hAnn]; exact Submodule.mem_top
    rw [Module.mem_annihilator] at h1
    have := h1 (Submodule.Quotient.mk b)
    rw [one_smul, Submodule.Quotient.mk_eq_zero] at this
    exact this
  intro b
  have hb : b ∈ N := by rw [htop]; exact Submodule.mem_top
  obtain ⟨c, hc⟩ := hb
  exact ⟨c, hc⟩

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FrobeniusMonomialExpansion
