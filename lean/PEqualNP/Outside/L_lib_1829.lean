import Mathlib
import PEqualNP.Defs


namespace PEqualNP.Outside.L_lib_1829_aux.Construction
open Finset Fintype

private theorem half_batch (B G p : Nat) (hp : 0 < p) (h : B ≤ p*G) :
    2*B^p ≤ (B+G)^p := by
  cases p with
  | zero => omega
  | succ n =>
    have bin (j : Nat) : B^(j+1) + (j+1)*G*B^j ≤ (B+G)^(j+1) := by
      induction j with
      | zero => simp
      | succ j ih =>
        have h' := Nat.mul_le_mul_right (B+G) ih
        calc
          _ ≤ (B^(j+1) + (j+1)*G*B^j)*(B+G) := by rw [pow_succ B (j+1), pow_succ B j]; ring_nf; omega
          _ ≤ _ := by simpa only [← pow_succ] using h'
    have h' := Nat.mul_le_mul_right (B^n) h
    calc
      _ = B^(n+1) + B*B^n := by ring
      _ ≤ _ := (Nat.add_le_add_left h' _).trans (bin n)

private theorem patterns_hit {q d m : Nat} {J : Type} [Fintype J]
    (hj : Fintype.card J ≤ 2^m) (S : J → Finset (Fin q))
    (v : J → Fin q → Bool) (hs : ∀ j, (S j).card ≤ d) :
    ∃ bank : Fin (2^d*(m+1)) → Fin q → Bool,
      ∀ j, ∃ i, ∀ z ∈ S j, bank i z = v j z := by
  classical
  let W := Fin q → Bool
  let N := 2^d*(m+1)
  let A := Fintype.card W
  let good (j : J) : Finset W := Fintype.piFinset (fun z => if z ∈ S j then {v j z} else univ)
  have good_iff (j : J) (w : W) : w ∈ good j ↔ ∀ z ∈ S j, w z = v j z := by
    change w ∈ Fintype.piFinset _ ↔ _
    rw [Fintype.mem_piFinset]
    constructor
    · intro h z hz
      simpa [hz] using h z
    · intro h z
      by_cases hz : z ∈ S j <;> simp [hz, h]
  have gcard (j : J) : (good j).card = 2^(q-(S j).card) := by
    change (Fintype.piFinset _).card = _
    rw [Fintype.card_piFinset]
    trans ∏ z : Fin q, (if z ∈ S j then 1 else 2 : Nat)
    · apply Finset.prod_congr rfl
      intro z _; split_ifs <;> simp
    · rw [Finset.prod_ite]; simp
      rw [show (univ.filter (fun x => x ∉ S j)) = (S j)ᶜ by ext; simp]
      rw [Finset.card_compl, Fintype.card_fin]
  let bad (j : J) : Finset (Fin N → W) := Fintype.piFinset (fun _ => (good j)ᶜ)
  have hb (j : J) : 2^(m+1) * (bad j).card ≤ A^N := by
    let B := (good j)ᶜ.card
    let G := (good j).card
    have addc : B+G = A := Finset.card_compl_add_card _
    have ge : A ≤ 2^d * G := by
      have bound := (S j).card_le_univ
      simp at bound
      have := hs j
      simp only [G, gcard, A, W, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ← pow_add]
      apply Nat.pow_le_pow_right (by decide); omega
    have hhalf := half_batch B G (2^d) (by positivity) (by omega)
    rw [addc] at hhalf
    have step := Nat.pow_le_pow_left hhalf (m+1)
    simpa only [bad, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Nat.mul_pow, ← pow_mul, B, N] using step
  by_contra! h
  have cover : (univ : Finset (Fin N → W)) = univ.biUnion bad := by
    symm
    apply Finset.eq_univ_of_forall
    intro bank
    obtain ⟨j, hj⟩ := h bank
    apply Finset.mem_biUnion.mpr ⟨j, mem_univ _, ?_⟩
    apply Fintype.mem_piFinset.mpr
    intro i; apply Finset.mem_compl.mpr
    intro hg
    obtain ⟨z,hz,hne⟩ := hj i
    exact hne ((good_iff j _).mp hg z hz)
  have h1 := Finset.card_biUnion_le (s := (univ : Finset J)) (t := bad)
  rw [← cover] at h1
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at h1
  have h2 := Nat.mul_le_mul_left (2^(m+1)) h1
  rw [Finset.mul_sum] at h2
  have h3 : 2^(m+1) * A^N ≤ Fintype.card J * A^N := h2.trans (by simpa using Finset.sum_le_sum (s := (univ : Finset J)) (fun j _ => hb j))
  have hA : 0 < A^N := by simp [A,W]
  have h4 := Nat.le_of_mul_le_mul_right h3 hA
  have : 0 < 2^m := by positivity
  omega

private theorem universal_bank (q d : Nat) :
    ∃ bank : Fin (2^d*(2*q+1)) → Fin q → Bool,
      ∀ (S : Finset (Fin q)) (w : Fin q → Bool), S.card ≤ d →
      ∃ i, ∀ z ∈ S, bank i z = w z := by
  classical
  let J := Finset (Fin q) × (Fin q → Bool)
  let S (j : J) := if j.1.card ≤ d then j.1 else ∅
  have hj : Fintype.card J ≤ 2^(2*q) := by
    simp [J, two_mul, pow_add]
  have hs (j : J) : (S j).card ≤ d := by
    unfold S; split_ifs with ht
    · exact ht
    · simp
  obtain ⟨bank,h⟩ := patterns_hit hj S Prod.snd hs
  refine ⟨bank, fun T w ht => ?_⟩
  simpa [S, ht] using h (T,w)

end PEqualNP.Outside.L_lib_1829_aux.Construction

namespace PEqualNP.Outside.L_lib_1829_aux.Construction

private theorem exact_price {a k t d D E : Nat} (ha : 0<a) (ht : 0<t) (hd : d≤t)
    (tight : 12*a*(t-d)≤t) (small : 2*D+k/a≤3*k) (overhead : 4*a*t*E≤k) :
    D/d + E ≤ 3*k/(2*t) := by
  have hd' : t ≤ 2*d := by
    have h := Nat.mul_le_mul_right (t-d) (show 2≤12*a by omega)
    omega
  let M := D/d
  have hm : M*d ≤ D := Nat.div_mul_le_self _ _
  have hm' := Nat.mul_le_mul_right M hd'
  have hmk : t*M≤3*k := by nlinarith only [hm, hm', small, Nat.zero_le (k/a)]
  have hu := Nat.mul_le_mul_right M tight
  have hrest : (2*(t-d)*M+2*t*E)*a≤k := by nlinarith only [hu,hmk,overhead]
  have hrest' := (Nat.le_div_iff_mul_le ha).mpr hrest
  apply (Nat.le_div_iff_mul_le (by omega)).mpr
  change (M+E)*(2*t) ≤ 3*k
  have heq : t=d+(t-d) := by omega
  nlinarith only [congrArg (· * M) heq, hm, hrest', small]

private theorem cube_vs_exp (c : Nat) : ∃ N : Nat, ∀ n ≥ N, c*(n+1)^3 ≤ 2^n := by
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1
    ((tendsto_pow_const_div_const_pow_of_one_lt 3 (by norm_num : 1 < (2:ℝ))).eventually_lt_const
      (show (0:ℝ) < 1/(8*(c+1:Nat):ℝ) by positivity))
  refine ⟨max N 1, fun n hn => ?_⟩
  have h := hN n (le_trans (le_max_left _ _) hn)
  change (n:ℝ)^3 / 2^n < 1/(8*(c+1:Nat):ℝ) at h
  have h' := (div_lt_div_iff₀ (by positivity) (by positivity)).mp h
  have h'' : n+1 ≤ 2*n := by omega
  have hc := Nat.pow_le_pow_left h'' 3
  have hcn := Nat.mul_le_mul_left c hc
  have hreal : (c:ℝ)*(2*(n:ℝ))^3 ≤ 2^n := by push_cast at h'; nlinarith only [h', pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 3]
  exact hcn.trans (by exact_mod_cast hreal)

private theorem budget_params (a : Nat) (ha : 0<a) :
    ∃ K : Nat, ∀ k t, K≤k → 2^(t-1)<k → k≤2^t →
    let b := 256*a
    let n := t/b
    let d := (b-8)*n
    0<t ∧ 0<n ∧ 0<d ∧ d≤t ∧ 12*a*(t-d)≤t ∧
    4*a*t*(32*(t+1)^2*2^(t-n))≤k := by
  let b := 256*a
  obtain ⟨N,hN⟩ := cube_vs_exp (256*a*b^3)
  let L := max N b
  refine ⟨2^(b*L), fun k t hK hlo hhi => ?_⟩
  let n := t/b
  change 0<t ∧ 0<n ∧ 0<(b-8)*n ∧ (b-8)*n≤t ∧ 12*a*(t-(b-8)*n)≤t ∧ _
  have hb : 8<b := by dsimp [b]; omega
  have hbt : b*L ≤ t := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (hK.trans hhi)
  have hnL : L ≤ n := (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa [Nat.mul_comm] using hbt)
  have hn : b ≤ n := (le_max_right _ _).trans hnL
  have hm : n*b≤t := Nat.div_mul_le_self _ _
  have hr : t%b < b := Nat.mod_lt _ (by omega)
  have he := Nat.mod_add_div t b
  change t%b + b*n = t at he
  have hbn : n≤t := (by nlinarith : n≤n*b) |>.trans hm
  have hbn' : b-8+8=b := by omega
  have hdpos : 0<(b-8)*n := Nat.mul_pos (by omega) (by omega)
  have hdiff : t-(b-8)*n = t%b+8*n := by
    have := congrArg (· * n) hbn'
    grind
  have htight : 12*a*(t-(b-8)*n)≤t := by
    rw [hdiff]
    have := Nat.mul_le_mul_left (12*a) (show t%b ≤ n by omega)
    dsimp [b] at hm
    nlinarith only [this,hm]
  refine ⟨by omega,by omega,hdpos,by nlinarith [congrArg (· * n) hbn'],htight,?_⟩
  have hpow := hN n ((le_max_left _ _).trans hnL)
  have hbase : t+1 ≤ b*(n+1) := by nlinarith only [hr,he]
  have hpc := Nat.pow_le_pow_left hbase 3
  have hpc' := Nat.mul_le_mul_left (256*a) hpc
  have hbd : 256*a*(t+1)^3 ≤ 2^n := hpc'.trans (by simpa [mul_pow,Nat.mul_assoc] using hpow)
  have hx := Nat.mul_le_mul_right (2^(t-n)) hbd
  rw [← pow_add, Nat.add_sub_of_le hbn] at hx
  have hlt : 2^t ≤ 2*k := by
    have e : t=t-1+1 := by omega
    calc 2^t = 2^(t-1)*2 := by conv_lhs => rw [e, pow_succ]
         _ ≤ 2*k := by omega
  have hs : t*(t+1)^2≤(t+1)^3 := by nlinarith
  have hs' := Nat.mul_le_mul_right (2^(t-n)) (Nat.mul_le_mul_left (256*a) hs)
  nlinarith only [hx,hlt,hs']

end PEqualNP.Outside.L_lib_1829_aux.Construction

namespace PEqualNP.Outside.L_lib_1829_aux.Construction
open Finset

def masked {q B : Nat} (bank : Fin B → Fin q → Bool) (p : Fin B × Fin (q+1) × Fin (q+1)) (z : Fin q) : Bool :=
  decide (p.2.1.val ≤ z.val ∧ z.val < p.2.2.val) && bank p.1 z

private theorem row_pieces {q d B : Nat} (hd : 0<d)
    (bank : Fin B → Fin q → Bool)
    (hbank : ∀ (S : Finset (Fin q)) (w : Fin q → Bool), S.card ≤ d → ∃ i, ∀ z ∈ S, bank i z = w z)
    (S : Finset (Fin q)) (w : Fin q → Bool) :
    ∃ piece : Fin (S.card / d + 1) → Fin B × Fin (q+1) × Fin (q+1),
      ∀ z ∈ S, w z = decide (∃ j, masked bank (piece j) z = true) := by
  classical
  let rank := (S.orderIsoOfFin rfl).symm
  let T (j : Nat) := S.attach.filter (fun z => (rank z).val/d = j)
  let V (j : Nat) := (T j).image Subtype.val
  have mem (j : Nat) {z : Fin q} (hz : z ∈ S) : z ∈ V j ↔ (rank ⟨z,hz⟩).val/d = j := by
    simp [V,T,hz]
  have vsub (j : Nat) : V j ⊆ S := by
    intro z hz
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hz
    exact v.property
  have bound (j : Nat) : (V j).card ≤ d := by
    apply (Finset.card_image_le).trans
    let rem (z : ↥S) : Fin d := ⟨(rank z).val % d,Nat.mod_lt _ hd⟩
    apply (Finset.card_le_card_of_injOn rem (t := Finset.univ) (by simp [Set.MapsTo]) ?_).trans (by simp)
    intro x hx y hy hxy
    have heq : (rank x).val % d = (rank y).val % d := congrArg Fin.val hxy
    have hx' : (rank x).val/d = j := (Finset.mem_filter.mp hx).2
    have hy' : (rank y).val/d = j := (Finset.mem_filter.mp hy).2
    apply rank.injective; apply Fin.ext
    have e := Nat.mod_add_div (rank x).val d
    have f := Nat.mod_add_div (rank y).val d
    rw [hx',heq] at e
    rw [hy'] at f
    exact e.symm.trans f
  choose idx hi using fun j => hbank (V j) w (bound j)
  let ends (j : Nat) : Fin (q+1) × Fin (q+1) := if h : (V j).Nonempty then
    (⟨((V j).min' h).val, by have := ((V j).min' h).isLt; omega⟩,
     ⟨((V j).max' h).val+1, by have := ((V j).max' h).isLt; omega⟩) else (0,0)
  have window (j : Nat) (z : Fin q) (hz : z∈S) :
      ((ends j).1.val ≤ z.val ∧ z.val < (ends j).2.val) ↔ z ∈ V j := by
    dsimp only [ends]; split
    next h =>
      let l := (V j).min' h
      let r := (V j).max' h
      have hl : l ∈ V j := (V j).min'_mem _
      have hr : r ∈ V j := (V j).max'_mem _
      constructor
      · rintro ⟨lo,up⟩
        have lo' : (⟨l,vsub j hl⟩ : ↥S) ≤ ⟨z,hz⟩ := lo
        have up' : (⟨z,hz⟩ : ↥S) ≤ ⟨r,vsub j hr⟩ := Nat.le_of_lt_succ up
        have rl := Nat.div_le_div_right (c := d) (show (rank ⟨l,vsub j hl⟩).val ≤ (rank ⟨z,hz⟩).val from rank.monotone lo')
        have rr := Nat.div_le_div_right (c := d) (show (rank ⟨z,hz⟩).val ≤ (rank ⟨r,vsub j hr⟩).val from rank.monotone up')
        apply (mem j hz).mpr
        exact le_antisymm (rr.trans (le_of_eq ((mem j (vsub j hr)).mp hr))) ((ge_of_eq ((mem j (vsub j hl)).mp hl)).trans rl)
      · intro hmem
        exact ⟨(V j).min'_le _ hmem, Nat.lt_succ_of_le ((V j).le_max' _ hmem)⟩
    next h => simp [Finset.not_nonempty_iff_eq_empty.mp h]
  refine ⟨fun j => (idx j,ends j), fun z hz => ?_⟩
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, masked, Bool.and_eq_true, window _ _ hz]
  constructor
  · intro hw
    let j := (rank ⟨z,hz⟩).val/d
    have hle := Nat.div_le_div_right (Nat.le_of_lt (rank ⟨z,hz⟩).isLt) (c := d)
    have hmem := (mem j hz).mpr rfl
    exact ⟨⟨j,by dsimp [j]; omega⟩, hmem, (hi j _ hmem).trans hw⟩
  · rintro ⟨j,hmem,hw⟩
    exact (hi j _ hmem).symm.trans hw

private theorem arrange {k H q d B : Nat} (hd : 0<d)
    (high : Fin k → Fin H) (low : Fin k → Fin q)
    (inj : ∀ r r', high r = high r' → low r = low r' → r=r')
    (bank : Fin B → Fin q → Bool)
    (hb : ∀ (S : Finset (Fin q)) (w : Fin q → Bool), S.card ≤ d → ∃ i, ∀ z ∈ S, bank i z = w z)
    (S : Finset (Fin 2 × Fin k)) (word : Fin 2 → Fin k → Bool) :
    ∃ (count : Fin 2 × Fin H → Nat)
      (pieces : ∀ v, Fin (count v) → Fin B × Fin (q+1) × Fin (q+1)),
      (∑ v, count v) ≤ S.card/d + 2*H ∧ ∀ z ∈ S,
      word z.1 z.2 = decide (∃ j, masked bank (pieces (z.1,high z.2) j) (low z.2) = true) := by
  classical
  let row (z : Fin 2 × Fin k) : Fin 2 × Fin H := (z.1,high z.2)
  let fiber v := S.filter (fun z => row z = v)
  let dom v := (fiber v).image (fun z => low z.2)
  let w (v : Fin 2 × Fin H) (p : Fin q) := if h : ∃ r, high r=v.2 ∧ low r=p then
    word v.1 h.choose else false
  have wrow (z : Fin 2 × Fin k) : w (row z) (low z.2) = word z.1 z.2 := by
    have ex : ∃ r, high r=(row z).2 ∧ low r=low z.2 := ⟨z.2,rfl,rfl⟩
    unfold w; rw [dite_eq_left ex]
    congr 1
    exact inj _ _ ex.choose_spec.1 ex.choose_spec.2
  choose p hp using fun v => row_pieces hd bank hb (dom v) (w v)
  refine ⟨fun v => (dom v).card/d+1,p,?_,?_⟩
  · rw [Finset.sum_add_distrib]; simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,smul_eq_mul,mul_one]
    apply Nat.add_le_add_right
    apply (Nat.le_div_iff_mul_le hd).mpr
    rw [Finset.sum_mul]
    calc
      _ ≤ ∑ v, (fiber v).card := Finset.sum_le_sum fun v _ => (Nat.div_mul_le_self _ _).trans Finset.card_image_le
      _ = S.card := by simpa [fiber] using Finset.sum_card_fiberwise_eq_card_filter S Finset.univ row
  · intro z hz
    rw [← wrow z]; exact hp (row z) _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hz,rfl⟩))

end PEqualNP.Outside.L_lib_1829_aux.Construction


namespace PEqualNP.Outside.L_lib_1829_aux.Construction
open PEqualNP PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

private structure Stage (n : Nat) where
  C : Circuit
  fan : FanInTwo C
  back : ReadsBack n C

private def Has {X n} (raw : X → List Bool) (s : Stage n) (f : X → Bool) : Prop :=
  ∃ i : Fin (n+s.C.size), ∀ x, (s.C.wires (raw x)).getD i.val false = f x

private def Ext {X n} (raw : X → List Bool) (s s' : Stage n) (g : Nat) : Prop :=
  s'.C.size ≤ s.C.size + g ∧ ∀ f, Has raw s f → Has raw s' f

private theorem selfExt {X n} {raw : X → List Bool} (s : Stage n) : Ext raw s s 0 := ⟨by simp, fun _ h => h⟩
private theorem composeExt {X n} {raw : X → List Bool} {s u v : Stage n} {a b : Nat}
    (h : Ext raw s u a) (h' : Ext raw u v b) : Ext raw s v (a+b) :=
  ⟨by have := h.1; have := h'.1; omega,fun f hf => h'.2 f (h.2 f hf)⟩

private theorem wires_len (gs : List Gate) (out : Nat) (x : List Bool) :
    (Circuit.wires ⟨gs,out⟩ x).length = x.length + gs.length := by
  induction gs generalizing x with
  | nil => simp [Circuit.wires]
  | cons g gs ih =>
    simp only [Circuit.wires,List.foldl_cons,List.length_cons]
    simpa [Circuit.wires, Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      ih (x ++ [g.op.eval (g.inputs.map (fun i => x.getD i false))])

private theorem addGate {X n} {raw : X → List Bool} (hr : ∀ x, (raw x).length=n)
    (s : Stage n) (op : GateOp) (hop : op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp))
    (args : List (Fin (n+s.C.size))) (hlen : args.length≤2) :
    ∃ u, Ext raw s u 1 ∧ Has raw u (fun x => op.eval (args.map (fun i => (s.C.wires (raw x)).getD i.val false))) := by
  let g : Gate := ⟨op,args.map Fin.val⟩
  let c : Circuit := ⟨s.C.gates++[g],0⟩
  have fan : FanInTwo c := by
    intro g' hg
    rcases List.mem_append.mp hg with h|h
    · exact s.fan _ h
    · obtain rfl := List.mem_singleton.mp h
      exact ⟨hop, by simpa [g] using hlen⟩
  have back : ReadsBack n c := by
    intro j hj i hi
    by_cases hj' : j < s.C.gates.length
    · apply s.back _ hj' _
      change i ∈ ((s.C.gates ++ [g]).getD j ⟨.or,[]⟩).inputs at hi
      rw [List.getD_append _ _ _ _ hj'] at hi
      exact hi
    · have : j=s.C.gates.length := by simpa [c] using (show j=s.C.gates.length by simp [c] at hj; omega)
      subst j
      simp [gateAt,c,g] at hi
      obtain ⟨z,_,rfl⟩ := hi
      exact z.isLt
  let u : Stage n := ⟨c,fan,back⟩
  have length (x : X) : (s.C.wires (raw x)).length=n+s.C.size := by
    simpa [hr,Circuit.size] using wires_len s.C.gates s.C.output (raw x)
  have w (x : X) : u.C.wires (raw x) = s.C.wires (raw x) ++
      [op.eval (args.map (fun i => (s.C.wires (raw x)).getD i.val false))] := by
    simp [u,c,g,Circuit.wires,List.foldl_append,List.map_map,Function.comp_def]
  have len : u.C.size = s.C.size+1 := by simp [u,c,Circuit.size]
  refine ⟨u,⟨len.le,?_⟩,?_⟩
  · rintro f ⟨i,hi⟩
    refine ⟨⟨i.val,by have := i.isLt; omega⟩,fun x => ?_⟩
    rw [w,List.getD_append _ _ _ _ (by rw [length]; exact i.isLt)]
    exact hi x
  · refine ⟨⟨n+s.C.size,by omega⟩, fun x => ?_⟩
    rw [w]
    have last (xs : List Bool) (v : Bool) (j : Nat) (h : xs.length = j) : (xs++[v]).getD j false = v := by subst j; simp
    exact last _ _ _ (length x)

private theorem addAnd {X n} {raw : X → List Bool} (hr : ∀ x, (raw x).length=n) {s : Stage n}
    {f g : X → Bool} (hf : Has raw s f) (hg : Has raw s g) :
    ∃ u, Ext raw s u 1 ∧ Has raw u (fun x => f x && g x) := by
  obtain ⟨i,hi⟩ := hf; obtain ⟨j,hj⟩ := hg
  have hg := addGate hr s .and (by simp) [i,j] (by simp)
  simp only [List.map_cons,List.map_nil,hi,hj] at hg
  simpa [GateOp.eval] using hg

private theorem addOr {X n} {raw : X → List Bool} (hr : ∀ x, (raw x).length=n) {s : Stage n}
    {f g : X → Bool} (hf : Has raw s f) (hg : Has raw s g) :
    ∃ u, Ext raw s u 1 ∧ Has raw u (fun x => f x || g x) := by
  obtain ⟨i,hi⟩ := hf; obtain ⟨j,hj⟩ := hg
  have hg := addGate hr s .or (by simp) [i,j] (by simp)
  simp only [List.map_cons,List.map_nil,hi,hj] at hg
  simpa [GateOp.eval] using hg

private theorem addNot {X n} {raw : X → List Bool} (hr : ∀ x, (raw x).length=n) {s : Stage n}
    {f : X → Bool} (hf : Has raw s f) : ∃ u, Ext raw s u 1 ∧ Has raw u (fun x => !f x) := by
  obtain ⟨i,hi⟩ := hf
  have hg := addGate hr s .not (by simp) [i] (by simp)
  simp only [List.map_cons,List.map_nil,hi] at hg
  simpa [GateOp.eval] using hg

private theorem ext_mono {X n} {raw : X → List Bool} {s s' : Stage n} {a b}
    (h : Ext raw s s' a) (hle : a≤b) : Ext raw s s' b :=
  ⟨h.1.trans (Nat.add_le_add_left hle _),h.2⟩

private theorem buildFamily {X n} {raw : X → List Bool} {I : Type} [DecidableEq I]
    (s : Stage n) (T : Finset I) (fs : I → X → Bool) (cost : I → Nat)
    (single : ∀ (u : Stage n), (∀ f, Has raw s f → Has raw u f) → ∀ i ∈ T,
        ∃ v, Ext raw u v (cost i) ∧ Has raw v (fs i)) :
    ∃ v, Ext raw s v (∑ i ∈ T, cost i) ∧ ∀ i ∈ T, Has raw v (fs i) := by
  induction T using Finset.induction_on with
  | empty => exact ⟨s,by simpa using selfExt (raw := raw) s,by simp⟩
  | @insert i T hi ih =>
    obtain ⟨u,hu,fu⟩ := ih (fun u pu j hj => single u pu j (Finset.mem_insert_of_mem hj))
    obtain ⟨v,hv,fv⟩ := single u hu.2 i (by simp)
    refine ⟨v,by simpa [Finset.sum_insert hi,Nat.add_comm] using composeExt hu hv,?_⟩
    intro j hj; rcases Finset.mem_insert.mp hj with rfl | hj
    · exact fv
    · exact hv.2 _ (fu _ hj)

private theorem orFold {X n} {raw : X → List Bool} (hr : ∀ x, (raw x).length=n)
    {I : Type} [DecidableEq I] (s : Stage n) (T : Finset I) (f : I → X → Bool)
    (zero : Has raw s (fun _ => false)) (hf : ∀ i ∈ T, Has raw s (f i)) :
    ∃ u, Ext raw s u T.card ∧ Has raw u (fun x => decide (∃ i ∈ T, f i x = true)) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨s,by simpa using selfExt (raw := raw) s,by simpa using zero⟩
  | @insert i T hi ih =>
    obtain ⟨u,hu,gu⟩ := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    obtain ⟨v,hv,gv⟩ := addOr hr (hu.2 _ (hf i (by simp))) gu
    refine ⟨v,by simpa [hi] using composeExt hu hv,?_⟩
    convert gv using 1
    funext x; simp

private theorem allFold {X n} {raw : X → List Bool} (hr : ∀ x, (raw x).length=n)
    {I : Type} [DecidableEq I] (s : Stage n) (T : Finset I) (f : I → X → Bool)
    (one : Has raw s (fun _ => true)) (hf : ∀ i ∈ T, Has raw s (f i)) :
    ∃ u, Ext raw s u T.card ∧ Has raw u (fun x => decide (∀ i ∈ T, f i x = true)) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨s,by simpa using selfExt (raw := raw) s,by simpa using one⟩
  | @insert i T hi ih =>
    obtain ⟨u,hu,gu⟩ := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    obtain ⟨v,hv,gv⟩ := addAnd hr (hu.2 _ (hf i (by simp))) gu
    refine ⟨v,by simpa [hi] using composeExt hu hv,?_⟩
    convert gv using 1
    funext x; simp

private theorem eqDecoder {X n l} {raw : X → List Bool} (hr : ∀ x, (raw x).length=n)
    (s : Stage n) (addr : X → Fin (2^l)) (bits : ∀ i : Fin l, Has raw s (fun x => (addr x).val.testBit i.val))
    (one : Has raw s (fun _ => true)) (v : Fin (2^l)) :
    ∃ u, Ext raw s u (2*l) ∧ Has raw u (fun x => decide (addr x = v)) := by
  classical
  let matchedBit (i : Fin l) (x : X) := decide ((addr x).val.testBit i.val = v.val.testBit i.val)
  obtain ⟨u,hu,hu'⟩ := buildFamily (raw := raw) s Finset.univ matchedBit (fun _ => 1) (by
    intro u h i _
    cases hv : v.val.testBit i.val with
    | false => simpa [matchedBit,hv] using addNot hr (h _ (bits i))
    | true => exact ⟨u,ext_mono (selfExt u) (Nat.zero_le _),by simpa [matchedBit,hv] using h _ (bits i)⟩)
  obtain ⟨v',hv,hv'⟩ := allFold hr u Finset.univ matchedBit (hu.2 _ one) hu'
  refine ⟨v',by simpa [two_mul] using composeExt hu hv,?_⟩
  have iff (x : X) : (∀ i : Fin l, matchedBit i x = true) ↔ addr x = v := by
    simp only [matchedBit,decide_eq_true_eq]; constructor
    · intro h; apply Fin.ext; apply Nat.eq_of_testBit_eq; intro i
      by_cases hi : i < l
      · exact h ⟨i,hi⟩
      · have hi' := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt hi)
        rw [Nat.testBit_lt_two_pow ((addr x).isLt.trans_le hi'),Nat.testBit_lt_two_pow (v.isLt.trans_le hi')]
    · rintro e i; simp [e]
  simpa [iff] using hv'

private theorem tabulate {X n q} {raw : X → List Bool} (hr : ∀ x, (raw x).length=n)
    (s : Stage n) (addr : X → Fin q) (select : ∀ v, Has raw s (fun x => decide (addr x = v)))
    (zero : Has raw s (fun _ => false)) (f : Fin q → Bool) :
    ∃ u, Ext raw s u q ∧ Has raw u (fun x => f (addr x)) := by
  classical
  let T := Finset.univ.filter (fun v => f v = true)
  obtain ⟨u,hu,hu'⟩ := orFold hr s T (fun v x => decide (addr x = v)) zero (fun v _ => select v)
  refine ⟨u,ext_mono hu (by simpa using T.card_le_univ),?_⟩
  simpa [T] using hu'

private theorem joinRows {X n H} {raw : X → List Bool} (hr : ∀ x, (raw x).length=n)
    (s : Stage n) (high : X → Fin H) (hsel : ∀ v, Has raw s (fun x => decide (high x = v)))
    (zero : Has raw s (fun _ => false)) (count : Fin 2 × Fin H → Nat)
    (fs : ∀ v, Fin (count v) → X → Bool) (hfs : ∀ v j, Has raw s (fs v j)) :
    ∃ u, Ext raw s u ((∑ v, count v)+4*H) ∧ ∀ i : Fin 2,
      Has raw u (fun x => decide (∃ j, fs (i, high x) j x = true)) := by
  classical
  let g (v : Fin 2 × Fin H) (x : X) := decide (high x=v.2) && decide (∃ j, fs v j x = true)
  obtain ⟨u,hu,hgu⟩ := buildFamily (raw := raw) s Finset.univ g (fun v => count v + 1) (by
    intro u pu v _
    obtain ⟨s',hs',hv'⟩ := orFold hr u Finset.univ (fs v) (pu _ zero) (fun j _ => pu _ (hfs v j))
    obtain ⟨s'',hs'',hv''⟩ := addAnd hr (hs'.2 _ (pu _ (hsel v.2))) hv'
    exact ⟨s'',by simpa using composeExt hs' hs'',by simpa [g] using hv''⟩)
  let f (i : Fin 2) (x : X) := decide (∃ j, fs (i,high x) j x = true)
  obtain ⟨v,hv,hfv⟩ := buildFamily (raw := raw) u Finset.univ f (fun _ => H) (by
    intro s' ps i _
    obtain ⟨s'',hs'',hf''⟩ := orFold hr s' Finset.univ (fun h => g (i,h)) (ps _ (hu.2 _ zero)) (fun h _ => ps _ (hgu (i,h) (by simp)))
    refine ⟨s'',by simpa using hs'',?_⟩
    convert hf'' using 1
    funext x; simp [f,g])
  refine ⟨v,?_,fun i => hfv i (by simp)⟩
  convert composeExt hu hv using 1
  simp [Finset.sum_add_distrib]; omega

end PEqualNP.Outside.L_lib_1829_aux.Construction

namespace PEqualNP.Outside.L_lib_1829_aux.Construction

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

private theorem bank_price {t n d : Nat} (h : d+5*n ≤ t) :
    let q := 2^n
    let H := 2^(t-n)
    2*n*q + 2*(t-n)*H + (2^d*(2*q+1))*(q+1)^2*q + 6*H ≤ 32*(t+1)^2*H := by
  let q := 2^n
  let H := 2^(t-n)
  change 2*n*q + 2*(t-n)*H + (2^d*(2*q+1))*(q+1)^2*q + 6*H ≤ 32*(t+1)^2*H
  have qpos : 1≤q := Nat.one_le_two_pow
  have qH : q≤H := Nat.pow_le_pow_right (by decide) (by omega)
  have hsmall : 2^d*q^4 ≤ H := by
    dsimp [q,H]; rw [← pow_mul, ← pow_add]; apply Nat.pow_le_pow_right (by decide); omega
  have hp : (2*q+1)*(q+1)^2 ≤ 12*q^3 := by
    have a : 2*q+1≤3*q := by omega
    have b : q+1≤2*q := by omega
    have := Nat.mul_le_mul a (Nat.pow_le_pow_left b 2)
    nlinarith only [this]
  have hBank := Nat.mul_le_mul_right q (Nat.mul_le_mul_left (2^d) hp)
  have hlow := Nat.mul_le_mul (show n≤t by omega) qH
  have hhigh := Nat.mul_le_mul_right H (Nat.sub_le t n)
  nlinarith only [hsmall,hBank,hlow,hhigh,Nat.zero_le (t*t*H),Nat.zero_le (t*H),Nat.zero_le H]

private def input (t : Nat) {k} (r : Fin k) := List.ofFn (fun i : Fin t => r.val.testBit i.val) ++ [false,true]

private theorem makeTables {k t n d : Nat} (hk : k≤2^t) (hd : 0<d) (hc : d+5*n≤t)
    (S : Finset (Fin 2 × Fin k)) (x : Fin 2 → Fin k → Bool) :
    ∃ (s : Stage (t+2)) (y : Fin 2 → Fin k → Bool),
      s.C.size ≤ S.card/d + 32*(t+1)^2*2^(t-n) ∧ (∀ i, Has (input t) s (y i)) ∧
        ∀ z ∈ S, x z.1 z.2 = y z.1 z.2 := by
  classical
  let q := 2^n
  let H := 2^(t-n)
  have hn : n≤t := by omega
  have hr (r : Fin k) : (input t r).length=t+2 := by simp [input]
  let base : Stage (t+2) := ⟨⟨[],0⟩, (by intro g hg; simp at hg), (by intro j hj; simp at hj)⟩
  have wire (i : Fin t) : Has (input t (k := k)) base (fun r => r.val.testBit i.val) := by
    refine ⟨⟨i.val, by have := i.isLt; simp [base,Circuit.size]; omega⟩,fun r => ?_⟩
    change ((List.ofFn (fun j : Fin t => r.val.testBit j.val)) ++ [false,true]).getD i.val false = _
    rw [List.getD_append _ _ _ _ (by simp)]
    simp
  have zero : Has (input t (k := k)) base (fun _ => false) := by
    refine ⟨⟨t,by simp [base,Circuit.size]⟩,fun r => ?_⟩
    simp [base,Circuit.wires,input,List.getD_eq_getElem?_getD]
  have one : Has (input t (k := k)) base (fun _ => true) := by
    refine ⟨⟨t+1,by simp [base,Circuit.size]⟩,fun r => ?_⟩
    simp [base,Circuit.wires,input,List.getD_eq_getElem?_getD]
  let low (r : Fin k) : Fin q := ⟨r.val % q,Nat.mod_lt _ (by positivity)⟩
  let high (r : Fin k) : Fin H := ⟨r.val / q,(Nat.div_lt_iff_lt_mul (by positivity)).mpr (by
    dsimp [H,q]; rw [← pow_add,Nat.sub_add_cancel hn]; exact r.isLt.trans_le hk)⟩
  have inj (r r' : Fin k) (hh : high r = high r') (hl : low r = low r') : r=r' := by
    apply Fin.ext
    have a : r.val / q = r'.val / q := congrArg Fin.val hh
    have b : r.val % q = r'.val % q := congrArg Fin.val hl
    have := Nat.mod_add_div r.val q; have := Nat.mod_add_div r'.val q; grind
  obtain ⟨sl,hsl,lsel⟩ := buildFamily (raw := input t (k := k)) base Finset.univ
    (fun v r => decide (low r = v)) (fun _ => 2*n) (by
      intro u pu v _; apply eqDecoder hr u low _ (pu _ one) v
      intro i; simpa [low,q,Nat.testBit_mod_two_pow,i.isLt] using pu _ (wire ⟨i.val,i.isLt.trans_le hn⟩))
  obtain ⟨sh,hsh,hsel⟩ := buildFamily (raw := input t (k := k)) sl Finset.univ
    (fun v r => decide (high r = v)) (fun _ => 2*(t-n)) (by
      intro u pu v _; apply eqDecoder hr u high _ (pu _ (hsl.2 _ one)) v
      intro i; simpa [high,q,Nat.testBit_div_two_pow] using pu _ (hsl.2 _ (wire ⟨i.val+n,by have := i.isLt; omega⟩)))
  obtain ⟨bank,hb⟩ := universal_bank q d
  obtain ⟨count,pieces,hcount,hword⟩ := arrange hd high low inj bank hb S x
  let I := Fin (2^d*(2*q+1)) × Fin (q+1) × Fin (q+1)
  obtain ⟨sb,hsb,masks⟩ := buildFamily (raw := input t (k := k)) sh (Finset.univ : Finset I)
    (fun p r => masked bank p (low r)) (fun _ => q) (by
      intro u pu p _; exact tabulate hr u low (fun v => pu _ (hsh.2 _ (lsel v (by simp))))
        (pu _ (hsh.2 _ (hsl.2 _ zero))) (masked bank p))
  let fs (v : Fin 2 × Fin H) (j : Fin (count v)) (r : Fin k) := masked bank (pieces v j) (low r)
  obtain ⟨out,ho,fo⟩ := joinRows hr sb high (fun v => hsb.2 _ (hsel v (by simp)))
    (hsb.2 _ (hsh.2 _ (hsl.2 _ zero))) count fs (fun v j => masks (pieces v j) (by simp))
  refine ⟨out,fun i r => decide (∃ j,fs (i,high r) j r = true),?_,fo,hword⟩
  have a := hsl.1; have b := hsh.1; have c := hsb.1; have e := ho.1
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,Fintype.card_prod,smul_eq_mul,I,base,Circuit.size,List.length_nil,zero_add] at a b c
  have price := bank_price hc
  change 2*n*q + 2*(t-n)*H + (2^d*(2*q+1))*(q+1)^2*q + 6*H ≤ 32*(t+1)^2*H at price
  change out.C.size ≤ S.card/d + 32*(t+1)^2*H
  simp only [Circuit.size] at e ⊢
  nlinarith only [a,b,c,e,hcount,price]

private theorem small : ∀ a : Nat, 1≤a → ∃ K : Nat, ∀ k t : Nat,
    K≤k → 2^(t-1)<k → k≤2^t → ∀ S : Finset (Fin 2 × Fin k), 2*S.card+k/a≤3*k →
    ∀ x : Fin 2 → Fin k → Bool, ∃ y : Fin 2 → Fin k → Bool,
    (∃ C : Circuit, FanInTwo C ∧ ReadsBack (t+2) C ∧ C.size≤3*k/(2*t) ∧
      ∃ out : Fin 2 → Fin (t+2+C.size), ∀ i r, (C.wires (input t r)).getD (out i).val false = y i r) ∧
    ∀ z ∈ S, x z.1 z.2 = y z.1 z.2 := by
  intro a ha
  obtain ⟨K,hK⟩ := budget_params a ha
  refine ⟨K,fun k t hk hlo hhi S hs x => ?_⟩
  let b := 256*a
  let n := t/b
  let d := (b-8)*n
  obtain ⟨ht,hn,hd,hdl,tight,price⟩ := hK k t hk hlo hhi
  have hb : 8≤b := by dsimp [b]; omega
  have hc : d+5*n≤t := by
    have e := congrArg (· * n) (Nat.sub_add_cancel hb)
    have m : n*b≤t := Nat.div_mul_le_self _ _
    dsimp [d]; nlinarith only [e,m,Nat.zero_le n]
  obtain ⟨s,y,sz,outputs,hmatch⟩ := makeTables hhi hd hc S x
  choose out hv using outputs
  exact ⟨y,⟨s.C,s.fan,s.back,sz.trans (exact_price ha ht hdl tight hs price),out,hv⟩,hmatch⟩

end PEqualNP.Outside.L_lib_1829_aux.Construction


namespace PEqualNP.Outside.L_lib_1829_aux.Edge

inductive Tree (A O : Type) where
  | ref : A → Tree A O
  | gate : O → Tree A O → Tree A O → Tree A O
  deriving DecidableEq

namespace Tree
variable {A O : Type}
def gates : Tree A O → ℕ
  | .ref _ => 0
  | .gate _ l r => l.gates + r.gates + 1

def refs : Tree A O → List A
  | .ref a => [a]
  | .gate _ l r => l.refs ++ r.refs

def shape : Tree A O → List (Option O)
  | .ref _ => [none]
  | .gate op l r => some op :: (l.shape ++ r.shape)

@[simp] theorem refs_length (t : Tree A O) : t.refs.length = t.gates + 1 := by
  induction t with
  | ref => rfl
  | gate op a b ha hb => simp [refs, gates, ha, hb]; omega

@[simp] theorem shape_length (t : Tree A O) : t.shape.length = 2*t.gates+1 := by
  induction t with
  | ref => rfl
  | gate op a b ha hb => simp [shape,gates,ha,hb]; omega

def parse : ℕ → List (Option O) → List A → Option (Tree A O × List (Option O) × List A)
  | 0, _, _ => none
  | _+1, none :: s, a :: r => some (.ref a, s, r)
  | n+1, some op :: s, r => do
    let (l,s,r) ← parse n s r
    let (h,s,r) ← parse n s r
    pure (.gate op l h, s, r)
  | _+1, _, _ => none

theorem parse_shape (t : Tree A O) (n : ℕ) (hn : t.gates < n)
    (s : List (Option O)) (r : List A) :
    parse n (t.shape ++ s) (t.refs ++ r) = some (t,s,r) := by
  induction t generalizing n s r with
  | ref a =>
    cases n with
    | zero => omega
    | succ n => rfl
  | gate op l h hl hh =>
    cases n with
    | zero => omega
    | succ n =>
      simp only [gates] at hn
      simp [shape,refs,List.append_assoc,parse,hl n (by omega),hh n (by omega)]

end Tree

abbrev Forest (A O : Type) := Tree A O × Tree A O
def size {A O : Type} (p : Forest A O) := p.1.gates+p.2.gates

abbrev Code (A O : Type) (b : ℕ) := (Fin (2*b+2) → Option O) × (Fin (b+2) → A)

def encode {A O : Type} [Inhabited A] (b : ℕ) (p : Forest A O) : Code A O b :=
  (fun i => (p.1.shape++p.2.shape).getD i.val none,
   fun i => (p.1.refs++p.2.refs).getD i.val default)

theorem ofFn_getD_pad {A : Type} (l : List A) (d : A) (n : ℕ) (h : l.length ≤ n) :
    List.ofFn (fun i : Fin n => l.getD i.val d) = l ++ List.replicate (n-l.length) d := by
  apply List.ext_getElem
  · simp; omega
  · intro i hi hj
    by_cases hl : i < l.length
    · simp [List.getElem_ofFn, hl,List.getD_eq_getElem?_getD]
    · simp [List.getElem_ofFn, List.getElem_append, hl,List.getD_eq_getElem?_getD]

def decode {A O : Type} (b : ℕ) (code : Code A O b) : Option (Forest A O) := do
  let (l,s,r) ← Tree.parse (b+1) (List.ofFn code.1) (List.ofFn code.2)
  let (h,_,_) ← Tree.parse (b+1) s r
  pure (l,h)

theorem decode_encode {A O : Type} [Inhabited A] (b : ℕ) (p : Forest A O) (hp : size p ≤ b) :
    decode b (encode b p) = some p := by
  rcases p with ⟨l,h⟩
  change l.gates + h.gates ≤ b at hp
  simp only [decode,encode]
  rw [ofFn_getD_pad _ _ _ (by simp; omega), ofFn_getD_pad _ _ _ (by simp; omega)]
  simp [List.append_assoc,Tree.parse_shape l (b+1) (by omega),Tree.parse_shape h (b+1) (by omega)]

theorem card_bounded_forests {A O : Type} [Fintype A] [Fintype O] [Inhabited A] (b : ℕ) :
    Nat.card {p : Forest A O // size p ≤ b} ≤
      (Fintype.card O + 1)^(2*b+2) * (Fintype.card A)^(b+2) := by
  let f (p : {p : Forest A O // size p ≤ b}) := encode b p.val
  have inj : Function.Injective f := by
    intro x y e
    have ee := congrArg (decode b) e
    change decode b (encode b x.val) = decode b (encode b y.val) at ee
    rw [decode_encode _ _ x.property,decode_encode _ _ y.property] at ee
    exact Subtype.ext (Option.some.inj ee)
  simpa [Code, Nat.card_eq_fintype_card] using Nat.card_le_card_of_injective f inj
end PEqualNP.Outside.L_lib_1829_aux.Edge

namespace PEqualNP.Outside.L_lib_1829_aux.Edge
namespace Tree
variable {A O : Type} [DecidableEq A] [DecidableEq O]

def nodes : Tree A O → Finset (Tree A O)
  | .ref _ => ∅
  | .gate op l r => insert (.gate op l r) (l.nodes ∪ r.nodes)

def expand {b : ℕ} : Tree (A ⊕ Fin b) O → List (Tree A O) → Option (Tree A O × List (Tree A O))
  | .ref (.inl a), h => some (.ref a,h)
  | .ref (.inr j), h => do
      let t ← h[j.val]?
      pure (t,h)
  | .gate op l r, h => do
      let (x,h) ← expand l h
      let (y,h) ← expand r h
      let t := gate op x y
      pure (t,t::h)

private theorem pack_aux (t : Tree A O) (S : Finset (Tree A O)) (b : ℕ) (hs : S.card ≤ b)
    (ht : t.nodes ⊆ S) (h : List (Tree A O)) (hd : h.Nodup) (hin : ∀ x ∈ h, x ∈ S) :
    ∃ (p : Tree (A ⊕ Fin b) O) (g : List (Tree A O)),
      expand p h = some (t,g) ∧ g.Nodup ∧ (∀ x ∈ g, x ∈ S) ∧
      g.length = h.length + p.gates ∧ (∀ x ∈ g, x ∈ h ∨ x.gates ≤ t.gates) := by
  induction t generalizing h with
  | ref a =>
    exact ⟨.ref (.inl a),h,rfl,hd,hin,by simp [gates], fun x hx => Or.inl hx⟩
  | gate op l r il ir =>
    let t := gate op l r
    have hm : t ∈ S := ht (by simp [t,nodes])
    by_cases seen : t ∈ h
    · have idx := List.idxOf_lt_length_iff.mpr seen
      have hlen : h.length ≤ b := calc
        h.length = h.toFinset.card := (List.toFinset_card_of_nodup hd).symm
        _ ≤ S.card := Finset.card_le_card (fun x hx => hin x (List.mem_toFinset.mp hx))
        _ ≤ b := hs
      let j : Fin b := ⟨h.idxOf t,by omega⟩
      refine ⟨.ref (.inr j),h,?_,hd,hin,by simp [gates],fun x hx => Or.inl hx⟩
      have hj : h[j.val]? = some t := by
        change h[h.idxOf t]? = some t
        rw [List.getElem?_eq_getElem idx]
        exact congrArg some (List.getElem_idxOf idx)
      simp [expand,hj,t]
    · have left : l.nodes ⊆ S := fun _ hx => ht (by simp [nodes,hx])
      have right : r.nodes ⊆ S := fun _ hx => ht (by simp [nodes,hx])
      obtain ⟨pl,hl,el,dl,sl,nl,smallL⟩ := il left h hd hin
      obtain ⟨pr,hr,er,dr,sr,nr,smallR⟩ := ir right hl dl sl
      have ltL : l.gates < t.gates := by simp [t,gates]
      have ltR : r.gates < t.gates := by simp [t,gates]
      have fresh : t ∉ hr := by
        intro hx
        rcases smallR t hx with hy|hy
        · rcases smallL t hy with hz|hz
          · exact seen hz
          · omega
        · omega
      refine ⟨.gate op pl pr,t::hr,?_,List.nodup_cons.mpr ⟨fresh,dr⟩,?_,?_,?_⟩
      · simp [expand,el,er,t]
      · simpa only [List.mem_cons, forall_eq_or_imp] using And.intro hm (sr)
      · simp [gates,nl,nr]; omega
      · intro x hx
        rcases List.mem_cons.mp hx with rfl|hx
        · exact Or.inr le_rfl
        · rcases smallR x hx with hy|hy
          · exact (smallL x hy).imp_right (fun hz => hz.trans ltL.le)
          · exact Or.inr (hy.trans ltR.le)

theorem pack_forest (p : Forest A O) (b : ℕ) (hp : (p.1.nodes ∪ p.2.nodes).card ≤ b) :
    ∃ q : Forest (A ⊕ Fin b) O, size q ≤ b ∧
      (do let (l,h) ← expand q.1 []
          let (r,_) ← expand q.2 h
          pure (l,r)) = some p := by
  let S := p.1.nodes ∪ p.2.nodes
  obtain ⟨l,h,el,dh,sh,nh,_⟩ := pack_aux p.1 S b hp Finset.subset_union_left [] (by simp) (by simp)
  obtain ⟨r,g,er,dg,sg,ng,_⟩ := pack_aux p.2 S b hp Finset.subset_union_right h dh sh
  refine ⟨(l,r),?_,by simp [el,er]⟩
  have bound : g.toFinset.card ≤ S.card := Finset.card_le_card (fun x hx => sg x (List.mem_toFinset.mp hx))
  rw [List.toFinset_card_of_nodup dg] at bound
  simp only [List.length_nil,zero_add] at nh
  change l.gates+r.gates ≤ b
  change S.card ≤ b at hp
  omega
end Tree
end PEqualNP.Outside.L_lib_1829_aux.Edge

namespace PEqualNP.Outside.L_lib_1829_aux.Edge
open PEqualNP.CircuitLowerBounds
abbrev Op := Bool → Bool → Bool
abbrev Expr (A : Type) := Tree A Op

def eval {A : Type} (env : A → Bool) : Expr A → Bool
  | .ref a => env a
  | .gate o x y => o (eval env x) (eval env y)

def next {A : Type} (d : A) (ws : List (Expr A)) (g : Gate) : Expr A :=
  match g.inputs with
  | [] => .gate (fun _ _ => g.op.eval []) (.ref d) (.ref d)
  | [i] => .gate (fun x _ => g.op.eval [x]) (ws.getD i (.ref d)) (.ref d)
  | i::j::_ => .gate (fun x y => g.op.eval [x,y]) (ws.getD i (.ref d)) (ws.getD j (.ref d))

theorem eval_read {A : Type} (env : A → Bool) (d : A) (hd : env d = false) (ws : List (Expr A)) (i : ℕ) :
    eval env (ws.getD i (.ref d)) = (ws.map (eval env)).getD i false := by
  have h : eval env (.ref d) = false := hd
  rw [← h, List.getD_map]

theorem eval_next {A : Type} (env : A → Bool) (d : A) (hd : env d=false) (ws : List (Expr A)) (g : Gate)
    (hg : g.inputs.length ≤ 2) :
    eval env (next d ws g) = g.op.eval (g.inputs.map (fun i => (ws.map (eval env)).getD i false)) := by
  obtain ⟨op,ins⟩ := g
  cases ins with
  | nil => rfl
  | cons i tail =>
    cases tail with
    | nil => simp only [next,eval,List.map_cons,List.map_nil,eval_read env d hd]
    | cons j rest =>
      cases rest with
      | nil => simp only [next,eval,List.map_cons,List.map_nil,eval_read env d hd]
      | cons k rest => simp at hg

def bankNodes {A : Type} [DecidableEq A] (ws : List (Expr A)) : Finset (Expr A) :=
  ws.toFinset.biUnion Tree.nodes

theorem read_nodes {A : Type} [DecidableEq A] (d : A) (ws : List (Expr A)) (i : ℕ) :
    (ws.getD i (.ref d)).nodes ⊆ bankNodes ws := by
  by_cases hi : i < ws.length
  · rw [List.getD_eq_getElem _ _ hi]
    intro x hx
    exact Finset.mem_biUnion.mpr ⟨_,List.mem_toFinset.mpr (List.getElem_mem hi),hx⟩
  · simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none (Nat.le_of_not_gt hi),Tree.nodes]

theorem next_nodes {A : Type} [DecidableEq A] (d : A) (ws : List (Expr A)) (g : Gate) :
    (next d ws g).nodes ⊆ insert (next d ws g) (bankNodes ws) := by
  have merge (op : Op) (x y : Expr A) (hx : x.nodes ⊆ bankNodes ws) (hy : y.nodes ⊆ bankNodes ws) :
      (.gate op x y : Expr A).nodes ⊆ insert (.gate op x y) (bankNodes ws) :=
    Finset.insert_subset_insert _ (Finset.union_subset hx hy)
  obtain ⟨op,ins⟩ := g
  cases ins with
  | nil => exact merge _ _ _ (by simp [Tree.nodes]) (by simp [Tree.nodes])
  | cons i tail =>
    cases tail with
    | nil => exact merge _ _ _ (read_nodes d ws i) (by simp [Tree.nodes])
    | cons j rest => exact merge _ _ _ (read_nodes d ws i) (read_nodes d ws j)

def emit {A : Type} (d : A) (ws : List (Expr A)) (g : Gate) := ws ++ [next d ws g]

theorem emit_card {A : Type} [DecidableEq A] (d : A) (ws : List (Expr A)) (g : Gate) :
    (bankNodes (emit d ws g)).card ≤ (bankNodes ws).card+1 := by
  refine (Finset.card_le_card (t := insert (next d ws g) (bankNodes ws)) ?_).trans
    (Finset.card_insert_le _ _)
  intro x hx
  obtain ⟨y,hy,hx⟩ := Finset.mem_biUnion.mp hx
  simp [emit] at hy
  rcases hy with rfl|hy
  · exact next_nodes d ws g hx
  · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨y,List.mem_toFinset.mpr hy,hx⟩)

theorem fold_card {A : Type} [DecidableEq A] (d : A) (ws : List (Expr A)) (gs : List Gate) :
    (bankNodes (gs.foldl (emit d) ws)).card ≤ (bankNodes ws).card + gs.length := by
  induction gs generalizing ws with
  | nil => simp
  | cons g gs ih =>
    have a := ih (emit d ws g)
    have b := emit_card d ws g
    simp only [List.foldl_cons,List.length_cons]
    omega

theorem fold_eval {A : Type} (env : A → Bool) (d : A) (hd : env d=false)
    (ws : List (Expr A)) (gs : List Gate) (hg : ∀ g ∈ gs, g.inputs.length ≤ 2) :
    (gs.foldl (emit d) ws).map (eval env) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (ws.map (eval env)) := by
  induction gs generalizing ws with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    rw [ih _ (fun x hx => hg x (List.mem_cons_of_mem _ hx))]
    simp [emit,eval_next env d hd ws g (hg g (by simp))]

end PEqualNP.Outside.L_lib_1829_aux.Edge

namespace PEqualNP.Outside.L_lib_1829_aux.Edge
open PEqualNP.CircuitLowerBounds
variable {X : Type} {n : ℕ}

def start (n : ℕ) : List (Expr (Fin n)) := List.ofFn fun i : Fin n => Tree.ref i

theorem start_empty (n : ℕ) : bankNodes (start n) = ∅ := by
  ext e
  simp [bankNodes,start,Tree.nodes]

def pairOut (env : X → Fin n → Bool) (p : Forest (Fin n) Op) : (X → Bool) × (X → Bool) :=
  (fun x => eval (env x) p.1, fun x => eval (env x) p.2)

def decodePair (env : X → Fin n → Bool) {b : ℕ} (p : Forest (Fin n ⊕ Fin b) Op) :
    Option ((X → Bool) × (X → Bool)) := do
  let (t,h) ← Tree.expand p.1 []
  let (u,_) ← Tree.expand p.2 h
  pure (pairOut env (t,u))

theorem physical_pack (env : X → Fin n → Bool) (d : Fin n) (hd : ∀ x, env x d=false)
    (C : Circuit) (hc : PEqualNP.MetaComplexity.FanInTwo C) (b : ℕ) (hb : C.size ≤ b) (i j : ℕ) :
    ∃ p : Forest (Fin n ⊕ Fin b) Op, size p ≤ b ∧ decodePair env p = some
      ((fun x => (C.wires (List.ofFn (env x))).getD i false),
       (fun x => (C.wires (List.ofFn (env x))).getD j false)) := by
  let ws := C.gates.foldl (emit d) (start n)
  let p : Forest (Fin n) Op := (ws.getD i (.ref d),ws.getD j (.ref d))
  have bound : (bankNodes ws).card ≤ b := by
    have h := fold_card d (start n) C.gates
    rw [start_empty,Finset.card_empty,zero_add] at h
    exact h.trans hb
  have sub : (p.1.nodes ∪ p.2.nodes) ⊆ bankNodes ws :=
    Finset.union_subset (read_nodes d ws i) (read_nodes d ws j)
  obtain ⟨q,hq,he⟩ := Tree.pack_forest p b ((Finset.card_le_card sub).trans bound)
  have eqWire (v : ℕ) (x : X) : eval (env x) (ws.getD v (.ref d)) =
      (C.wires (List.ofFn (env x))).getD v false := by
    rw [eval_read (env x) d (hd x)]
    have h := fold_eval (env x) d (hd x) (start n) C.gates (fun g hg => (hc g hg).2)
    change (ws.map _).getD v false = _
    rw [show ws.map (eval (env x)) = C.wires (List.ofFn (env x)) by
      simpa [ws,start,Circuit.wires,List.map_ofFn,Function.comp_def,eval] using h]
  have he' : decodePair env q = some (pairOut env p) := by
    unfold decodePair
    have h := congrArg (Option.map (pairOut env)) he
    cases el : Tree.expand q.1 [] with
    | none => simp [el] at h
    | some pair =>
      obtain ⟨l,hp⟩ := pair
      cases er : Tree.expand q.2 hp with
      | none => simp [el,er] at h
      | some pp => obtain ⟨r,hr⟩ := pp; simpa [el,er] using h
  refine ⟨q,hq,he'.trans ?_⟩
  congr 1
  exact Prod.ext (funext (eqWire i)) (funext (eqWire j))

theorem count_pairs [Fintype X] (env : X → Fin n → Bool) (d : Fin n) (hd : ∀ x, env x d=false)
    (b : ℕ) (E : Finset ((X → Bool) × (X → Bool)))
    (covers : ∀ e ∈ E, ∃ C : Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ b ∧
      ∃ i j : ℕ, (fun x => (C.wires (List.ofFn (env x))).getD i false) = e.1 ∧
        (fun x => (C.wires (List.ofFn (env x))).getD j false) = e.2) :
    E.card ≤ 17^(2*b+2)*(n+b)^(b+2) := by
  classical
  let : Inhabited (Fin n ⊕ Fin b) := ⟨.inl d⟩
  have pick (e : ↥E) : ∃ p : {p : Forest (Fin n ⊕ Fin b) Op // size p ≤ b},
      decodePair env p.val = some e.val := by
    obtain ⟨C,hc,hb,i,j,hi,hj⟩ := covers e.val e.property
    obtain ⟨p,hp,he⟩ := physical_pack env d hd C hc b hb i j
    exact ⟨⟨p,hp⟩,by rw [hi,hj] at he; exact he⟩
  choose f hf using pick
  have inj : Function.Injective f := by
    intro x y h
    have := (hf x).symm.trans ((congrArg (fun p => decodePair env (Subtype.val p)) h).trans (hf y))
    exact Subtype.ext (Option.some.inj this)
  have fixed := card_bounded_forests (A := Fin n ⊕ Fin b) (O := Op) b
  let : Finite {p : Forest (Fin n ⊕ Fin b) Op // size p ≤ b} :=
    Finite.of_injective (fun p => encode b p.val) (by
      intro x y e
      exact Subtype.ext (Option.some.inj ((decode_encode b x.val x.property).symm.trans
        ((congrArg (decode b) e).trans (decode_encode b y.val y.property)))))
  have h := (Nat.card_le_card_of_injective f inj).trans fixed
  simpa [Nat.card_eq_fintype_card,Op] using h

end PEqualNP.Outside.L_lib_1829_aux.Edge

namespace PEqualNP.Outside.L_lib_1829_aux.Edge

theorem quadratic_le_pow (t : ℕ) (ht : 8 ≤ t) : t*t ≤ 2^(t-1) := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ t ht ih =>
    have e : t+1-1 = (t-1)+1 := by omega
    rw [e,pow_succ]
    nlinarith [Nat.mul_self_le_mul_self (show 2 ≤ t by omega)]

theorem power_count (n b t : ℕ) (h : n+b ≤ 2^t) :
    17^(2*b+2)*(n+b)^(b+2) ≤ 2^(10*(b+1)+t*(b+2)) := by
  calc
    _ ≤ (2^5)^(2*b+2) * (2^t)^(b+2) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (Nat.pow_le_pow_left h _)
    _ = _ := by simp only [←pow_mul,←pow_add]; congr 1; omega

theorem threshold (d : ℕ) (hd : 1 ≤ d) : ∀ k t : ℕ, 2^(256*d) ≤ k →
    2^(t-1) < k → k ≤ 2^t →
    let s := 3*k/(2*t)
    let count := fun b => 17^(2*b+2)*(t+2+b)^(b+2)
    count s ^ 2 ≤ 2^(3*k+k/d) := by
  intro k t hK hlow hhigh s count
  have ht : 256*d ≤ t := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (hK.trans hhigh)
  have h8 : 8 ≤ t := by omega
  have hquad := (quadratic_le_pow t h8).trans hlow.le
  have kt : 128*d*(t+1) ≤ k := by
    have aux := Nat.mul_le_mul_right t ht
    nlinarith [Nat.mul_le_mul_right (128*d) (show 1 ≤ t by omega)]
  have hs : s*(2*t) ≤ 3*k := Nat.div_mul_le_self _ _
  have hsmall : 128*d*s ≤ k := by
    have z := Nat.mul_le_mul_left s ht
    nlinarith
  have sl : 4*s ≤ k := by nlinarith [Nat.mul_le_mul_left s hd]
  have scale : t+2+s ≤ 2^t := by
    refine le_trans ?_ hhigh
    nlinarith [Nat.mul_le_mul_right (t+1) hd]
  have hpow := Nat.pow_le_pow_left (power_count (t+2) s t scale) 2
  apply hpow.trans
  rw [←pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  have err : (20*(s+1)+4*t)*d ≤ k := by nlinarith
  have frac := (Nat.le_div_iff_mul_le (by omega : 0<d)).mpr err
  nlinarith
end PEqualNP.Outside.L_lib_1829_aux.Edge
namespace PEqualNP.Outside.L_lib_1829_aux.Edge
open Finset
abbrev Table (k : ℕ) := Fin k → Bool
open PEqualNP.CircuitLowerBounds
open Finset

def rawBits {k t : ℕ} (a : Fin k) := List.ofFn (fun j : Fin t => a.val.testBit j.val) ++ [false,true]
def bitEnv {k t : ℕ} (a : Fin k) (i : Fin (t+2)) := (rawBits (t:=t) a).getD i.val false

theorem bitEnv_false {k t : ℕ} (a : Fin k) :
    bitEnv (t:=t) a ⟨t,by omega⟩ = false := by simp [bitEnv,rawBits]

theorem bitEnv_raw {k t : ℕ} (a : Fin k) : List.ofFn (bitEnv (t:=t) a) = rawBits (t:=t) a := by
  unfold bitEnv
  rw [ofFn_getD_pad _ _ _ (by simp [rawBits])]
  simp [rawBits]

def joinAt {k : ℕ} (t b : ℕ) (f g : Table k) := ∃ C : Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack (t+2) C ∧ C.size ≤ b ∧
  ∃ i j : Fin (t+2+C.size), (fun x => (C.wires (rawBits (t:=t) x)).getD i.val false) = f ∧
    (fun x => (C.wires (rawBits (t:=t) x)).getD j.val false) = g

end PEqualNP.Outside.L_lib_1829_aux.Edge

namespace PEqualNP.Outside.L_lib_1829_aux.Count
open Finset PEqualNP.CircuitLowerBounds
open PEqualNP.Outside.L_lib_1829_aux.Edge

noncomputable section
local instance (P : Prop) : Decidable P := Classical.propDecidable P

abbrev Names (k : ℕ) := Fin 2 → Fin k → Bool
abbrev Sites (k : ℕ) := Finset (Fin 2 × Fin k)
def Matches {k : ℕ} (S : Sites k) (x y : Names k) : Prop := ∀ z ∈ S, x z.1 z.2 = y z.1 z.2
def support {k : ℕ} (p : Names k → Prop) := univ.filter p
def Rare (a k : ℕ) (p : Names k → Prop) : Prop := 2^(k/(2*a)) * (support p).card ≤ 2^(2*k)
def Accept (k t : ℕ) (y : Names k) : Prop := ∃ C : Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack (t+2) C ∧
  C.size ≤ 3*k/(2*t) ∧ ∃ out : Fin 2 → Fin (t+2+C.size), ∀ i r,
    (C.wires (rawBits (t:=t) r)).getD (out i).val false = y i r

def fiber {k : ℕ} (S : Sites k) (w : Names k) := univ.filter (fun x => Matches S x w)

theorem fiber_card {k : ℕ} (S : Sites k) (w : Names k) : (fiber S w).card = 2^(2*k-S.card) := by
  classical
  let write (v : (↥(Sᶜ) → Bool)) : Names k := fun i r =>
    if h : (i,r) ∈ Sᶜ then v ⟨(i,r),h⟩ else w i r
  have inj : Function.Injective write := by
    intro f g e
    funext z
    have eq := congrFun (congrFun e z.val.1) z.val.2
    simpa [write,show z.val ∉ S from mem_compl.mp z.property] using eq
  have eq : fiber S w = univ.image write := by
    ext x
    simp only [fiber,mem_filter,mem_univ,true_and,mem_image]
    constructor
    · intro hx
      refine ⟨fun z => x z.val.1 z.val.2, ?_⟩
      funext i r
      dsimp [write]
      split_ifs with h
      · rfl
      · exact (hx (i,r) (by simpa using h)).symm
    · rintro ⟨v,rfl⟩ z hz
      simp [write,hz]
  rw [eq,card_image_of_injective _ inj]
  simp

private def endpoints {k : ℕ} (y : Names k) : Table k × Table k := (y 0,y 1)

private theorem endpoints_injective (k : ℕ) : Function.Injective (@endpoints k) := by
  intro x y h
  funext i
  fin_cases i
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

private theorem accept_join {k t : ℕ} {y : Names k} (hy : Accept k t y) :
    joinAt t (3*k/(2*t)) (y 0) (y 1) := by
  obtain ⟨C,hfan,hback,hsize,outs,hval⟩ := hy
  exact ⟨C,hfan,hback,hsize,outs 0,outs 1,funext (hval 0),funext (hval 1)⟩

private theorem edge_majorizes (k t : ℕ) :
    (univ.filter (Accept k t)).card ≤
      (univ.filter (fun z : Table k × Table k => joinAt t (3*k/(2*t)) z.1 z.2)).card := by
  apply card_le_card_of_injOn endpoints _ (endpoints_injective k).injOn
  intro y hy
  exact mem_filter.mpr ⟨mem_univ _, accept_join ((mem_filter.mp hy).2)⟩

private theorem numeric_count (k t : ℕ) :
    (univ.filter (Accept k t)).card ≤ 17^(2*(3*k/(2*t))+2)*(t+2+(3*k/(2*t)))^(3*k/(2*t)+2) := by
  have edge := edge_majorizes k t
  let s := 3*k/(2*t)
  let E₁ := univ.filter (fun z : Table k × Table k => joinAt t s z.1 z.2)
  have reduce : E₁.card ≤ 17^(2*s+2)*(t+2+s)^(s+2) := by
    apply count_pairs bitEnv ⟨t,by omega⟩ bitEnv_false
    intro z hz
    obtain ⟨C,hc,_,hb,i,j,hi,hj⟩ := (mem_filter.mp hz).2
    exact ⟨C,hc,hb,i.val,j.val,by simpa only [bitEnv_raw] using hi,by simpa only [bitEnv_raw] using hj⟩
  exact edge.trans reduce
theorem accept_count {a : ℕ} (ha : 1 ≤ a) : ∃ K : ℕ, ∀ k t : ℕ, K ≤ k →
    2^(t-1) < k → k ≤ 2^t → (univ.filter (Accept k t)).card ^ 2 ≤ 2^(3*k+k/(4*a)) := by
  refine ⟨2^(256*(4*a)),?_⟩
  intro k t hk hlo hhi
  have bound := threshold (4*a) (by omega) k t hk hlo hhi
  exact (Nat.pow_le_pow_left (numeric_count k t) 2).trans bound
theorem large {a k : ℕ} (p : Names k → Prop)
    (hcount : (univ.filter p).card ^ 2 ≤ 2^(3*k+k/(4*a)))
    (S : Sites k) (hS : 3*k + 2*(k/a) ≤ 2*S.card) : Rare a k (fun x => ∃ y, p y ∧ Matches S x y) := by
  classical
  let A := univ.filter p
  have cardS : S.card ≤ 2*k := by simpa using S.card_le_univ
  have halves : k/(2*a) = k/a/2 := by rw [Nat.div_div_eq_div_mul,Nat.mul_comm a 2]
  have fourths : k/(4*a) = k/a/4 := by rw [Nat.div_div_eq_div_mul,Nat.mul_comm a 4]
  have count : A.card ≤ 2^(S.card-k/(2*a)) := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    apply hcount.trans
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have eq : support (fun x => ∃ y, p y ∧ Matches S x y) = A.biUnion (fiber S) := by
    ext x
    simp [support,A,fiber]
  unfold Rare
  rw [eq]
  calc
    _ ≤ 2^(k/(2*a)) * (A.card * 2^(2*k-S.card)) := Nat.mul_le_mul_left _
      (card_biUnion_le_card_mul _ _ _ fun y _ => (fiber_card S y).le)
    _ ≤ 2^(k/(2*a)) * (2^(S.card-k/(2*a)) * 2^(2*k-S.card)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ count)
    _ = _ := by rw [←pow_add,←pow_add]; congr 1; omega

theorem cnf {a k : ℕ} (p : Names k → Prop)
    (small : ∀ (S : Sites k), 2*S.card + k/a ≤ 3*k → ∀ x, ∃ y, p y ∧ Matches S x y)
    (m : ℕ) (sets : Fin m → Sites k) (words : Fin m → Names k) (hm : m ≤ 2^(3*k/2-k/a))
    (sound : ∀ x, p x → ¬ ∃ j, Matches (sets j) x (words j)) :
    Rare a k (fun x => ∃ j, Matches (sets j) x (words j)) := by
  classical
  let n := 3*k/2-k/a
  let q := k/(2*a)
  have half : q = k/a/2 := by dsimp [q]; rw [Nat.div_div_eq_div_mul,Nat.mul_comm a 2]
  have divle := Nat.div_le_self k a
  have restore : n + k/a = 3*k/2 := Nat.sub_add_cancel (by omega)
  have qle : q ≤ k/a := half.trans_le (Nat.div_le_self _ _)
  have room : n+q ≤ 2*k := by omega
  have width (j : Fin m) : n+q ≤ (sets j).card := by
    have bad : ¬ 2*(sets j).card + k/a ≤ 3*k := by
      intro h
      obtain ⟨y,hy,heq⟩ := small _ h (words j)
      exact sound y hy ⟨j,fun z hz => (heq z hz).symm⟩
    dsimp [n]; omega
  let fibers (j : Fin m) := fiber (sets j) (words j)
  have eq : support (fun x => ∃ j, Matches (sets j) x (words j)) = univ.biUnion fibers := by
    ext x
    simp [support,fibers,fiber]
  have fbound (j : Fin m) : (fibers j).card ≤ 2^(2*k-(n+q)) := by
    dsimp [fibers]; rw [fiber_card]
    exact Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left (width j) _)
  unfold Rare
  rw [eq]
  calc
    _ ≤ 2^q * (m * 2^(2*k-(n+q))) := Nat.mul_le_mul_left _ (by
      simpa using card_biUnion_le_card_mul univ fibers _ fun j _ => fbound j)
    _ ≤ 2^q * (2^n * 2^(2*k-(n+q))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hm)
    _ = _ := by rw [←pow_add,←pow_add]; congr 1; omega

end
end PEqualNP.Outside.L_lib_1829_aux.Count

namespace PEqualNP.Outside.L_lib_1829_aux.Count
theorem from_small
    (small : ∀ a : ℕ, 1 ≤ a → ∃ K : ℕ, ∀ k t : ℕ, K ≤ k → 2^(t-1) < k → k ≤ 2^t →
      ∀ S : Sites k, 2*S.card+k/a ≤ 3*k → ∀ x : Names k, ∃ y, Accept k t y ∧ Matches S x y) : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ a : Nat, 1 ≤ a → ∃ K : Nat, ∀ k t : Nat, K ≤ k → 2^(t-1) < k → k ≤ 2^t →
  let names := Fin 2 → Fin k → Bool
  let raw := fun r : Fin k => List.ofFn (fun i : Fin t => r.val.testBit i.val) ++ [false,true]
  let accepts := fun y : names => ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack (t+2) C ∧
    C.size ≤ 3*k/(2*t) ∧ ∃ out : Fin 2 → Fin (t+2+C.size), ∀ i r,
      (C.wires (raw r)).getD (out i).val false = y i r
  let matches_ := fun (S : Finset (Fin 2 × Fin k)) (x y : names) =>
    ∀ z ∈ S, x z.1 z.2 = y z.1 z.2
  let rare := fun (p : names → Prop) =>
    2^(k/(2*a)) * ((Finset.univ : Finset names).filter p).card ≤ 2^(2*k)
  (∀ S : Finset (Fin 2 × Fin k),
    let extends_ := fun x : names => ∃ y : names, accepts y ∧ matches_ S x y
    (2*S.card + k/a ≤ 3*k → ∀ x, extends_ x) ∧
    (3*k + 2*(k/a) ≤ 2*S.card → rare extends_)) ∧
  ∀ (m : Nat) (sets : Fin m → Finset (Fin 2 × Fin k)) (words : Fin m → names),
    m ≤ 2^(3*k/2-k/a) →
    let rejected := fun x : names => ∃ j, matches_ (sets j) x (words j)
    (∀ x, accepts x → ¬ rejected x) → rare rejected) := by
  classical
  intro a ha
  obtain ⟨K₁,h₁⟩ := small a ha
  obtain ⟨K₂,h₂⟩ := accept_count ha
  refine ⟨max K₁ K₂,?_⟩
  intro k t hk hlo hhi names raw accepts matches_ rare
  have hs := h₁ k t ((le_max_left _ _).trans hk) hlo hhi
  have hc := h₂ k t ((le_max_right _ _).trans hk) hlo hhi
  have bridge (p : names → Prop) (h : Rare a k p) : rare p := by
    unfold Rare support at h
    dsimp only [rare]
    apply le_trans _ h
    apply Nat.mul_le_mul_left
    apply Finset.card_le_card
    intro x hx
    simpa only [Finset.mem_filter,Finset.mem_univ,true_and] using hx
  constructor
  · intro S extends_
    refine ⟨hs S,?_⟩
    intro hS
    apply bridge extends_
    exact large (Accept k t) hc S hS
  · intro m sets words hm rejected sound
    apply bridge rejected
    exact cnf (Accept k t) hs m sets words hm sound

end PEqualNP.Outside.L_lib_1829_aux.Count

theorem PEqualNP.Outside.L_lib_1829 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ a : Nat, 1 ≤ a → ∃ K : Nat, ∀ k t : Nat, K ≤ k → 2^(t-1) < k → k ≤ 2^t →
  let names := Fin 2 → Fin k → Bool
  let raw := fun r : Fin k => List.ofFn (fun i : Fin t => r.val.testBit i.val) ++ [false,true]
  let accepts := fun y : names => ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack (t+2) C ∧
    C.size ≤ 3*k/(2*t) ∧ ∃ out : Fin 2 → Fin (t+2+C.size), ∀ i r,
      (C.wires (raw r)).getD (out i).val false = y i r
  let matches_ := fun (S : Finset (Fin 2 × Fin k)) (x y : names) =>
    ∀ z ∈ S, x z.1 z.2 = y z.1 z.2
  let rare := fun (p : names → Prop) =>
    2^(k/(2*a)) * ((Finset.univ : Finset names).filter p).card ≤ 2^(2*k)
  (∀ S : Finset (Fin 2 × Fin k),
    let extends_ := fun x : names => ∃ y : names, accepts y ∧ matches_ S x y
    (2*S.card + k/a ≤ 3*k → ∀ x, extends_ x) ∧
    (3*k + 2*(k/a) ≤ 2*S.card → rare extends_)) ∧
  ∀ (m : Nat) (sets : Fin m → Finset (Fin 2 × Fin k)) (words : Fin m → names),
    m ≤ 2^(3*k/2-k/a) →
    let rejected := fun x : names => ∃ j, matches_ (sets j) x (words j)
    (∀ x, accepts x → ¬ rejected x) → rare rejected) := by
  exact PEqualNP.Outside.L_lib_1829_aux.Count.from_small PEqualNP.Outside.L_lib_1829_aux.Construction.small
