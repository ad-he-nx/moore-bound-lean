module

public import HalvingLinesStripData1

@[expose] public section


namespace HalvingLines
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem stripCertificate1_chunk48 : stripCertificateChunkCheck30 1 stripCertificate1 12288 = true := by
  decide +kernel

theorem stripCertificate1_chunk49 : stripCertificateChunkCheck30 1 stripCertificate1 12544 = true := by
  decide +kernel

theorem stripCertificate1_chunk50 : stripCertificateChunkCheck30 1 stripCertificate1 12800 = true := by
  decide +kernel

theorem stripCertificate1_chunk51 : stripCertificateChunkCheck30 1 stripCertificate1 13056 = true := by
  decide +kernel

theorem stripCertificate1_chunk52 : stripCertificateChunkCheck30 1 stripCertificate1 13312 = true := by
  decide +kernel

theorem stripCertificate1_chunk53 : stripCertificateChunkCheck30 1 stripCertificate1 13568 = true := by
  decide +kernel

theorem stripCertificate1_chunk54 : stripCertificateChunkCheck30 1 stripCertificate1 13824 = true := by
  decide +kernel

theorem stripCertificate1_chunk55 : stripCertificateChunkCheck30 1 stripCertificate1 14080 = true := by
  decide +kernel

end HalvingLines
