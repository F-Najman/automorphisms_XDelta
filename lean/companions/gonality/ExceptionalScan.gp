\\ Exact traces for the only prime powers where Weil permits a ratio above 24.
scan(N, D, twist) = {
  my(base = mftraceform([N, 2, 1], 1),
     extra = if(D == 1, 0, mftraceform([N, 2, D], 1)),
     max1 = 0, max2 = 0, p1 = 0, p2 = 0, t1, t2, count, ratio);
  forprime(p = 11, 529,
    t1 = mfcoef(base, p);
    if(D != 1, t1 += twist * mfcoef(extra, p));
    ratio = (p + 1 - t1) / (p + 1);
    if(ratio > max1, max1 = ratio; p1 = p);
    if(p <= 23,
      t2 = mfcoef(base, p^2) - p * mfcoef(base, 1);
      if(D != 1,
        t2 += twist * (mfcoef(extra, p^2) - p * kronecker(D, p) * mfcoef(extra, 1)));
      count = p^2 + 1 - t2;
      if(p == 11, print([N, D, twist, count]));
      ratio = count / (p^2 + 1);
      if(ratio > max2, max2 = ratio; p2 = p)
    )
  );
  [N, D, twist, p1, max1, p2, max2]
};

print("The rows with four entries give [level, conductor, sign, F121 agreement].");
print("The rows with seven entries give [level, conductor, sign, p, max at p, p, max at p^2].");
{
for(i = 1, 3,
  D = [5, 21, 105][i];
  print(scan(630, D, 1));
  print(scan(630, D, -1))
);
}
print(scan(1050, 1, 1));
print(scan(1260, 1, 1));
